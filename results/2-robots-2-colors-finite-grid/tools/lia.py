"""Tiny linear integer arithmetic toolkit for the symbolic proof engine.

Affine expressions are dicts {var: int coeff, 1: int const}.  A context holds a set of
constraints E >= 0 over integer variables, plus substitutions done so far.
Infeasibility is checked with Fourier-Motzkin elimination over the rationals, with
integer tightening (divide by the gcd of the variable coefficients, floor the constant).
Both steps are sound for integers: "infeasible" is always correct; "feasible" may be a
false positive (an integer-empty polytope), which only costs an unnecessary branch.
"""
from math import gcd, floor
from fractions import Fraction


def E(*args, **kw):
    """E(3) constant, E('x') variable, E({'x':2, 1:-1})"""
    if len(args) == 1 and isinstance(args[0], dict):
        d = dict(args[0])
    elif len(args) == 1 and isinstance(args[0], int):
        d = {1: args[0]}
    elif len(args) == 1 and isinstance(args[0], str):
        d = {args[0]: 1}
    else:
        d = {}
    d.update(kw)
    return norm(d)


def norm(d):
    return {k: v for k, v in d.items() if v != 0}


def add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
    return norm(r)


def sub(a, b):
    return add(a, b, -1)


def scale(a, c):
    return norm({k: v * c for k, v in a.items()})


def const(a):
    return a.get(1, 0)


def is_const(a):
    return all(k == 1 for k in a)


def vars_of(a):
    return {k for k in a if k != 1}


def subst(a, var, expr):
    if var not in a:
        return a
    c = a[var]
    r = {k: v for k, v in a.items() if k != var}
    return add(r, scale(expr, c))


def show(a):
    if not a:
        return '0'
    parts = []
    for k in sorted((k for k in a if k != 1), key=str):
        c = a[k]
        parts.append(('%+d' % c if abs(c) != 1 else ('+' if c > 0 else '-')) + str(k))
    if 1 in a:
        parts.append('%+d' % a[1])
    s = ''.join(parts)
    return s[1:] if s.startswith('+') else s


def tighten(e):
    vs = [abs(v) for k, v in e.items() if k != 1]
    if not vs:
        return e
    g = 0
    for v in vs:
        g = gcd(g, v)
    if g <= 1:
        return e
    r = {k: v // g for k, v in e.items() if k != 1}
    c = e.get(1, 0)
    r[1] = floor(Fraction(c, g))
    return norm(r)


def infeasible(cons, limit=4000):
    """cons: list of affine dicts meaning E >= 0.  True if no integer solution (sound)."""
    cs = []
    seen = set()
    for e in cons:
        e = tighten(e)
        if is_const(e):
            if const(e) < 0:
                return True
            continue
        key = tuple(sorted(e.items(), key=str))
        if key not in seen:
            seen.add(key)
            cs.append(e)
    if not cs:
        return False
    vs = set()
    for e in cs:
        vs |= vars_of(e)
    # eliminate the variable with the fewest pos*neg pairs
    best = None
    for v in vs:
        p = sum(1 for e in cs if e.get(v, 0) > 0)
        n = sum(1 for e in cs if e.get(v, 0) < 0)
        cost = p * n - p - n
        if best is None or cost < best[0]:
            best = (cost, v)
    v = best[1]
    pos = [e for e in cs if e.get(v, 0) > 0]
    neg = [e for e in cs if e.get(v, 0) < 0]
    rest = [e for e in cs if e.get(v, 0) == 0]
    new = list(rest)
    for a in pos:
        for b in neg:
            ca, cb = a[v], -b[v]
            new.append(add(scale(a, cb), scale(b, ca)))
            if len(new) > limit:
                return False   # give up: report feasible (sound)
    return infeasible(new, limit)


class Split(Exception):
    """raised by the engine when a question is undecided; carries the options"""
    def __init__(self, options, why=''):
        self.options = options      # list of ('ge', expr) / ('eq', expr) / ('par', var)
        self.why = why


class Ctx:
    def __init__(self, cons=None, orig=None, fresh=0, trail=None):
        self.cons = list(cons or [])
        self.orig = dict(orig or {})      # original parameter -> expr in current vars
        self.fresh = fresh
        self.trail = list(trail or [])    # human-readable list of case choices

    def copy(self):
        return Ctx(self.cons, self.orig, self.fresh, self.trail)

    def entails_ge(self, e):
        """True if constraints imply e >= 0"""
        return infeasible(self.cons + [add(scale(e, -1), E(-1))])

    def feasible(self):
        return not infeasible(self.cons)

    # --- questions (raise Split when undecided) ---
    def sign(self, e, why=''):
        """returns -1, 0, +1"""
        if is_const(e):
            c = const(e)
            return (c > 0) - (c < 0)
        ge0 = self.entails_ge(e)
        le0 = self.entails_ge(scale(e, -1))
        if ge0 and le0:
            return 0
        if self.entails_ge(add(e, E(-1))):
            return 1
        if self.entails_ge(add(scale(e, -1), E(-1))):
            return -1
        opts = []
        if not ge0:
            opts.append(('ge', add(scale(e, -1), E(-1))))       # e <= -1
        opts.append(('eq', e))
        if not le0:
            opts.append(('ge', add(e, E(-1))))                  # e >= 1
        raise Split(opts, why)

    def is_zero(self, e, why=''):
        return self.sign(e, why) == 0

    def ge(self, e, why=''):
        """is e >= 0 ?"""
        if is_const(e):
            return const(e) >= 0
        if self.entails_ge(e):
            return True
        if self.entails_ge(add(scale(e, -1), E(-1))):
            return False
        raise Split([('ge', e), ('ge', add(scale(e, -1), E(-1)))], why)

    def parity(self, e, why=''):
        """0 or 1; may raise a parity split on a variable with an odd coefficient"""
        odd = [k for k, v in e.items() if k != 1 and v % 2]
        if not odd:
            return const(e) % 2
        raise Split([('par', sorted(odd, key=str)[0], 0), ('par', sorted(odd, key=str)[0], 1)], why)

    # --- applying an option: returns the new ctx and the substitution (var, expr) or None ---
    def apply(self, opt):
        c = self.copy()
        sb = None
        if opt[0] == 'ge':
            c.cons.append(opt[1])
            c.trail.append(show(opt[1]) + '>=0')
        elif opt[0] == 'eq':
            e = opt[1]
            unit = [k for k, v in e.items() if k != 1 and abs(v) == 1]
            if unit:
                # prefer eliminating the most recently created / least 'global' variable
                order = {'y': 0}
                v = sorted(unit, key=lambda k: (order.get(k, 1), str(k)))[0]
                coef = e[v]
                rest = {k: val for k, val in e.items() if k != v}
                expr = scale(rest, -coef)       # v = -rest/coef, coef = +-1
                sb = (v, expr)
                c.trail.append('%s=%s' % (v, show(expr)))
            else:
                c.cons += [e, scale(e, -1)]
                c.trail.append(show(e) + '=0')
        elif opt[0] == 'par':
            v, r = opt[1], opt[2]
            c.fresh += 1
            nv = '%s%d' % (str(v).rstrip('0123456789'), c.fresh)
            expr = {nv: 2, 1: r}
            sb = (v, expr)
            c.trail.append('%s=2%s+%d' % (v, nv, r))
        if sb:
            v, expr = sb
            c.cons = [subst(e, v, expr) for e in c.cons]
            c.orig = {k: subst(e, v, expr) for k, e in c.orig.items()}
        return c, sb
