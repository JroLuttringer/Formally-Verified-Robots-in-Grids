"""Certificate exporter: runs the Python symbolic engine (engine.py) on each proof
obligation of PROOF.md and dumps the configuration graph as JSON, so that the Coq
development can *replay and re-check* it with its own verified checker.
Nothing exported here is trusted by Coq: the graph is only a hint.

usage: python export_cert.py OUTDIR
"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, ROOT)
ALGO_FILE = os.path.join(ROOT, '5-robots-4-colors.web-algo')
sys.argv = [sys.argv[0], ALGO_FILE] + sys.argv[1:]
import sim, engine
from engine import Aff, Cluster, State
import prove_all as P

_last = {}
_orig_plan = engine.plan_advance


def _plan(st, regs, M):
    r = _orig_plan(st, regs, M)
    _last['r'] = r
    return r


engine.plan_advance = _plan


def aff(e):
    e = e if isinstance(e, Aff) else Aff(e)
    for s in e.c:
        assert s in ('a', 'b'), s
    return [e.k, e.c.get('a', 0), e.c.get('b', 0)]


def node_json(st):
    return [[aff(c.ax), aff(c.ay), [[p[0], p[1], col] for p, col in c.pat]] for c in st.cl]


def export_graph(g):
    """topological order + per-node info"""
    out = {}
    for a, b, r in g.edges:
        out.setdefault(a, []).append(b)
    indeg = {k: 0 for k in g.nodes}
    for a, b, r in g.edges:
        indeg[b] += 1
    order = []
    q = [g.start]
    while q:
        k = q.pop()
        order.append(k)
        for b in out.get(k, []):
            indeg[b] -= 1
            if indeg[b] == 0:
                q.append(b)
    assert len(order) == len(g.nodes)
    idx = {k: i for i, k in enumerate(order)}
    nodes = []
    for k in order:
        st = g.nodes[k]
        ent = {'cl': node_json(st), 'succ': sorted(set(idx[b] for b in out.get(k, [])))}
        if k in g.terminal:
            ent['term'] = True
        else:
            _last.clear()
            engine.successors_sym(P.ALGO, st.copy(), P.M)
            r = _last.get('r')
            if r is not None and r != 'none':
                kk, per, V = r
                ent['ff'] = {'k': aff(kk), 'P': per}
        nodes.append(ent)
    return nodes


def run(st, stop, max_events=400000):
    engine.THETA_NEEDED[0] = 0
    g = engine.run(P.ALGO, st, P.M, stop, max_events=max_events)
    g.check_and_cover()
    return g


def main(outdir):
    os.makedirs(outdir, exist_ok=True)
    a, b = Aff.sym('a'), Aff.sym('b')
    jobs = [('T', a, b)]
    jobs += [('TA%d' % av, Aff(av), b) for av in range(9, 20, 2)]
    jobs += [('TB%d' % bv, a, Aff(bv)) for bv in range(5, 20, 2)]
    jobs += [('C', a, Aff(3))]
    for name, x, y in jobs:
        g = run(P.S(x, y), P.stop)
        nodes = export_graph(g)
        nb = sum(1 for n in nodes if len(n['succ']) > 1)
        nff = sum(1 for n in nodes if 'ff' in n)
        print(name, 'nodes', len(nodes), 'branching', nb, 'ff', nff, 'theta', engine.THETA_NEEDED[0], flush=True)
        with open(os.path.join(outdir, name + '.json'), 'w') as f:
            json.dump({'name': name, 'a': aff(x), 'b': aff(y), 'nodes': nodes}, f)


if __name__ == '__main__':
    main(sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, '..', 'certs'))
