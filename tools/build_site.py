"""Check every results/*/result.yml and build the static site into _site/.

    python tools/build_site.py            # check + build
    python tools/build_site.py --check    # check only (used by CI)

Needs PyYAML. Exits with an error message if a result.yml breaks the rules in README.md.
"""
import sys, os, json, shutil, glob
import yaml

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ENUMS = {
    'status': ['solved', 'partial', 'open'],
    'result_type': ['algorithm', 'impossibility', 'open-problem'],
    'human_involvement.level': ['human-only', 'human-led-ai-assisted', 'joint', 'ai-led-human-guided', 'ai-only'],
    'human_involvement.found_by': ['human', 'joint', 'ai'],
    'proofs.human_readable.status': ['none', 'sketch', 'complete'],
    'proofs.computer_check.status': ['none', 'partial', 'complete'],
    'proofs.formal.status': ['none', 'partial', 'complete'],
    'model.synchrony': ['fsync', 'ssync', 'async'],
    'model.dimension': ['2d', '3d'],
    'model.topology': ['infinite-grid', 'finite-grid', 'torus', 'cuboid'],
    'model.chirality': ['with-chirality', 'without-chirality'],
    'model.opacity': ['opaque', 'transparent'],
    'model.colors-mode': ['fixed-colors', 'modifiable-colors'],
}
REQUIRED = ['id', 'title', 'summary', 'status', 'result_type', 'date', 'statement', 'question.source',
            'model.task', 'model.topology', 'model.robots', 'model.colors', 'model.range', 'model.chirality',
            'model.synchrony', 'ai.models', 'people', 'human_involvement.level', 'human_involvement.found_by',
            'human_involvement.checked_by', 'proofs.human_readable.status', 'proofs.computer_check.status',
            'proofs.formal.status', 'help_wanted']
CHECKERS = ['ai', 'human', 'computer', 'formal-proof']
QUANTITIES = ['colors', 'robots', 'range']


def get(d, path):
    for k in path.split('.'):
        if not isinstance(d, dict) or k not in d:
            return None
        d = d[k]
    return d


def check(folder, r):
    errs = []
    for k in REQUIRED:
        if get(r, k) in (None, ''):
            errs.append('missing ' + k)
    for k, vals in ENUMS.items():
        v = get(r, k)
        if v is not None and v not in vals:
            errs.append('%s = %r, expected one of %s' % (k, v, vals))
    if r.get('id') != os.path.basename(folder):
        errs.append('id must equal the folder name')
    for c in get(r, 'human_involvement.checked_by') or []:
        if c not in CHECKERS:
            errs.append('checked_by: unknown %r' % c)
    for k in ('proofs.human_readable.path', 'proofs.computer_check.path', 'proofs.formal.path',
              'files.algorithm', 'files.simulator_link'):
        p = get(r, k)
        if p and not os.path.exists(os.path.join(folder, p)):
            errs.append('%s points to a missing file: %s' % (k, p))
    bounds = r.get('bounds') or []
    if not isinstance(bounds, list):
        errs.append('bounds must be a list (one entry per quantity)')
        bounds = []
    for b in bounds:
        q = b.get('quantity')
        if q not in QUANTITIES:
            errs.append('bounds: quantity %r, expected one of %s' % (q, QUANTITIES))
        for side in ('before', 'after'):
            v = b.get(side) or {}
            if not all(isinstance(v.get(k), int) for k in ('lower', 'upper')) or v['lower'] > v['upper']:
                errs.append('bounds %s.%s needs integers lower <= upper' % (q, side))
        # a lower bound may go down: that happens when a published impossibility is refuted
        if not errs and b['after']['upper'] > b['before']['upper']:
            errs.append('bounds %s: the upper bound "after" must not be larger than "before"' % q)
        if not b.get('source'):
            errs.append('bounds %s: say where "before" comes from (source)' % q)
    if get(r, 'proofs.formal.status') == 'complete' and not get(r, 'proofs.formal.system'):
        errs.append('a complete formal proof needs proofs.formal.system')
    return errs


def load():
    out, bad = [], False
    for f in sorted(glob.glob(os.path.join(ROOT, 'results', '*', 'result.yml'))):
        folder = os.path.dirname(f)
        with open(f, encoding='utf-8') as fh:
            r = yaml.safe_load(fh)
        r['date'] = str(r.get('date'))
        errs = check(folder, r)
        for e in errs:
            print('%s: %s' % (os.path.relpath(f, ROOT), e))
        bad |= bool(errs)
        link = get(r, 'files.simulator_link')
        if link:
            r['simulator_url'] = open(os.path.join(folder, link), encoding='utf-8').read().strip()
        out.append(r)
    return out, bad


def main():
    results, bad = load()
    if bad:
        sys.exit('result.yml check failed')
    print('%d results OK' % len(results))
    if '--check' in sys.argv:
        return
    site = os.path.join(ROOT, '_site')
    shutil.rmtree(site, ignore_errors=True)
    shutil.copytree(os.path.join(ROOT, 'site'), site)
    shutil.copytree(os.path.join(ROOT, 'results'), os.path.join(site, 'results'),
                    ignore=shutil.ignore_patterns(
                        '__pycache__', '*.vo', '*.vok', '*.vos', '*.glob', '*.pkl', '.*.aux',
                        '.lia.cache', '.nia.cache', 'Makefile.coq', 'Makefile.coq.conf', '.Makefile.coq.d'))
    import time
    v = str(int(time.time()))
    idx = os.path.join(site, 'index.html')
    html = open(idx, encoding='utf-8').read()
    html = html.replace('href="style.css"', 'href="style.css?v=' + v + '"').replace('src="app.js"', 'src="app.js?v=' + v + '"')
    open(idx, 'w', encoding='utf-8').write(html)
    repo = os.environ.get('GITHUB_REPOSITORY', '')
    data = {'results': results, 'repo': ('https://github.com/' + repo) if repo else ''}
    with open(os.path.join(site, 'results.json'), 'w', encoding='utf-8') as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
    print('site built in _site/')


if __name__ == '__main__':
    main()
