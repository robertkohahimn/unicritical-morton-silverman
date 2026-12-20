#!/usr/bin/env python3
"""ref1_sec_algebra.py -- Sections 5, 6 and 7 of the referee checks.

  5  Proposition 2.3: symbolic proof of the cross-ratio / Moebius / Pluecker identities (exact polynomial
     arithmetic), part (a) by exhaustive search over m in {1..delta+1}^k, part (b) by brute-force counting.
  6  every algebraic and constant inequality in Steps 0-6 of Theorem V, in the outline of Theorem V' and in
     Theorem W (exact rational arithmetic), reproduction of the report's CHECK J table, and the bookkeeping of
     the referee's Propositions E, F, G.
  7  the referee's Lemmas A-D (local estimates, tree structure, energy bounds, clustering) on exact p-adic
     data, on complex samples and on rational preperiodic points of z^2 + c; local accounting of Step 5.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd, isqrt, log
import cmath
import math

import ref1_local as loc
import ref1_nf as nf
from ref1_local import LocalNF, first_diff
from ref1_util import LOG
from ref1_sec_trees import batch

LOG2 = math.log(2.0)

# ------------------------------------------------------------------ exact multivariate polynomials over Q


def mp_var(nv, i):
    e = [0] * nv
    e[i] = 1
    return {tuple(e): 1}


def mp_const(nv, c):
    return {(0,) * nv: c} if c else {}


def mp_add(a, b, sb=1):
    r = dict(a)
    for e, c in b.items():
        v = r.get(e, 0) + sb * c
        if v:
            r[e] = v
        else:
            r.pop(e, None)
    return r


def mp_sub(a, b):
    return mp_add(a, b, -1)


def mp_scale(a, s):
    return {e: c * s for e, c in a.items()} if s else {}


def mp_mul(a, b):
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            v = r.get(e, 0) + c1 * c2
            if v:
                r[e] = v
            else:
                r.pop(e, None)
    return r


def mp_prod(*fs):
    r = fs[0]
    for f in fs[1:]:
        r = mp_mul(r, f)
    return r


def mp_subst(a, subs, nv_out):
    """Substitute the polynomial subs[i] (in nv_out variables) for the i-th variable of a."""
    r = {}
    cache = {}
    for e, c in a.items():
        term = mp_const(nv_out, c)
        for i, ei in enumerate(e):
            if ei:
                key = (i, ei)
                if key not in cache:
                    pw = mp_const(nv_out, 1)
                    for _ in range(ei):
                        pw = mp_mul(pw, subs[i])
                    cache[key] = pw
                term = mp_mul(term, cache[key])
        r = mp_add(r, term)
    return r


def mp_eval(a, vals):
    tot = 0
    for e, c in a.items():
        t = c
        for v, ei in zip(vals, e):
            if ei:
                t *= v ** ei
        tot += t
    return tot


def mp_deg(a):
    return max((sum(e) for e in a), default=-1)


# =============================================================================================== SECTION 5


def sym_identities():
    nv = 5
    a, b, c, e, m = (mp_var(nv, i) for i in range(5))
    S, M = mp_sub, mp_mul
    n = 0
    # Pluecker: (a-c)(e-b) + (a-e)(b-c) = (c-e)(b-a)        [A_{i,1} + A_{i,2} = 1]
    n += LOG.check(mp_sub(mp_add(M(S(a, c), S(e, b)), M(S(a, e), S(b, c))), M(S(c, e), S(b, a))) == {},
                   "Pluecker identity (a-c)(e-b) + (a-e)(b-c) = (c-e)(b-a)")
    # x - m = m (e-a)(b-c) / ((c-e)(b-a))
    n += LOG.check(mp_sub(mp_sub(mp_prod(m, S(a, c), S(e, b)), mp_prod(m, S(c, e), S(b, a))), mp_prod(m, S(e, a), S(b, c))) == {},
                   "x_i - m_i = m_i (e-a)(b-c)/((c-e)(b-a))")
    # psi(e) = (alpha e + beta)/(gamma e + delta)
    alpha = M(m, S(a, c))
    beta = mp_scale(mp_prod(m, S(a, c), b), -1)
    gamma = S(a, b)
    delta = M(c, S(b, a))
    num = mp_add(M(alpha, e), beta)
    den = mp_add(M(gamma, e), delta)
    n += LOG.check(mp_sub(num, mp_prod(m, S(a, c), S(e, b))) == {} and mp_sub(den, M(S(c, e), S(b, a))) == {},
                   "x_i = psi_i(e_i) with psi = (alpha e + beta)/(gamma e + delta)")
    n += LOG.check(mp_sub(mp_sub(M(alpha, delta), M(beta, gamma)), mp_prod(m, S(a, c), S(b, a), S(c, b))) == {},
                   "Moebius determinant = m (a-c)(b-a)(c-b)")
    ident = [mp_var(nv, i) for i in range(5)]
    at = lambda f, w: mp_subst(f, ident[:3] + [w] + ident[4:], nv)
    n += LOG.check(at(num, b) == {} and mp_sub(at(num, a), M(m, at(den, a))) == {} and at(den, c) == {},
                   "psi(b) = 0, psi(a) = m, psi(c) = infinity")
    # the lemma's second cross-ratio (q-a)(p-b)/((q-p)(b-a)) with (p,q) = (c,e) is -A_2
    n += LOG.check(mp_add(M(S(e, a), S(c, b)), mp_scale(M(S(a, e), S(b, c)), -1)) == {},
                   "(q-a)(p-b) = (a-q)(b-p): the second cross-ratio of Lemma 3.9(b) is -A_{i,2}")
    return n


def g2_of(g, k):
    """g2(X, M) = g(X_1, M_1 - X_1, ..., X_k, M_k - X_k, -sum M_j) as a polynomial in 2k variables."""
    nv = 2 * k
    subs = []
    tot = {}
    for j in range(k):
        subs.append(mp_var(nv, j))
        subs.append(mp_sub(mp_var(nv, k + j), mp_var(nv, j)))
        tot = mp_add(tot, mp_var(nv, k + j))
    subs.append(mp_scale(tot, -1))
    return mp_subst(g, subs, nv)


def spec_M(g2, k, ms):
    subs = [mp_var(k, j) for j in range(k)] + [mp_const(k, mm) for mm in ms]
    return mp_subst(g2, subs, k)


def random_form(rng, n, deg, nterms):
    g = {}
    for _ in range(nterms):
        e = [0] * n
        for _ in range(deg):
            e[rng.randrange(n)] += 1
        g = mp_add(g, {tuple(e): rng.choice([-3, -2, -1, 1, 2, 3])})
    return g


def lin_M(n, k, i, j, t):
    """The linear form (Z_{2i-1} + Z_{2i}) - t (Z_{2j-1} + Z_{2j}); on H it becomes M_i - t M_j."""
    f = mp_add(mp_var(n, 2 * i), mp_var(n, 2 * i + 1))
    return mp_sub(f, mp_scale(mp_add(mp_var(n, 2 * j), mp_var(n, 2 * j + 1)), t))


def part_a(rng):
    stats = Counter()
    worst = Fr(0)
    forms = []
    for k in (1, 2, 3):
        n = 2 * k + 1
        for deg in (1, 2, 3):
            for _ in range(14):
                forms.append((k, deg, random_form(rng, n, deg, rng.randint(2, 5)), "random"))
        if k >= 2:
            forms.append((k, 1, lin_M(n, k, 0, 1, 1), "M_1 - M_2"))
            forms.append((k, 2, mp_mul(lin_M(n, k, 0, 1, 1), lin_M(n, k, 0, 1, 2)), "(M_1-M_2)(M_1-2M_2)"))
            forms.append((k, 3, mp_prod(lin_M(n, k, 0, 1, 1), lin_M(n, k, 0, 1, 2), lin_M(n, k, 1, 0, 2)), "3 lines"))
            forms.append((k, 2, mp_mul(lin_M(n, k, 0, 1, 1), mp_var(n, 0)), "(M_1-M_2) Z_1"))
        forms.append((k, 2, mp_mul(mp_var(n, 0), mp_var(n, 1)), "Z_1 Z_2"))
        # a form vanishing identically on H must be rejected (g2 = 0)
        s = {}
        for i in range(n):
            s = mp_add(s, mp_var(n, i))
        forms.append((k, 2, mp_mul(s, mp_var(n, 0)), "(sum Z) Z_1"))
    for k, deg, g, name in forms:
        if not g:
            continue
        deg = mp_deg(g)
        g2 = g2_of(g, k)
        if name == "(sum Z) Z_1":
            LOG.check(g2 == {}, "2.3(a): a form in the ideal of H gives g2 = 0")
            stats["on_H"] += 1
            continue
        if not g2:
            stats["on_H"] += 1
            continue
        LOG.check(mp_deg(g2) == deg, "2.3(a): g2 is a nonzero polynomial of degree delta")
        bad = total = 0
        for ms in product(range(1, deg + 2), repeat=k):
            total += 1
            bad += spec_M(g2, k, ms) == {}
        LOG.check(bad < total and bad <= deg * (deg + 1) ** (k - 1),
                  "2.3(a) k=%d delta=%d %s: %d of %d vectors m have G = 0" % (k, deg, name, bad, total))
        stats["forms"] += 1
        worst = max(worst, Fr(bad, deg * (deg + 1) ** (k - 1)))
        if name == "M_1 - M_2":
            # delta + 1 values are needed: on {1..delta}^k = {1}^k every m is bad
            LOG.check(spec_M(g2, k, (1,) * k) == {} and bad == deg * (deg + 1) ** (k - 1),
                      "2.3(a): g = Z_1+Z_2-Z_3-Z_4 kills m = (1,...,1); the range {1..delta+1} is needed and the count is sharp")
    # the linear isomorphism (X, M) -> cone over H and its inverse
    for k in (1, 2, 3, 4):
        n = 2 * k + 1
        nv = 2 * k
        img = []
        tot = {}
        for j in range(k):
            img.append(mp_var(nv, j))
            img.append(mp_sub(mp_var(nv, k + j), mp_var(nv, j)))
            tot = mp_add(tot, mp_var(nv, k + j))
        img.append(mp_scale(tot, -1))
        ssum = {}
        for f in img:
            ssum = mp_add(ssum, f)
        inv_ok = all(img[2 * j] == mp_var(nv, j) and mp_add(img[2 * j], img[2 * j + 1]) == mp_var(nv, k + j) for j in range(k))
        LOG.check(ssum == {} and inv_ok, "2.3(a): (X,M) -> (X_1, M_1-X_1, ..., -sum M) maps onto the cone over H with inverse X_j = Z_{2j-1}, M_j = Z_{2j-1}+Z_{2j}")
    return stats, worst


def part_b(rng):
    stats = Counter()
    maxratio = Fr(0)
    for trial in range(260):
        k = rng.choice((1, 1, 2, 2, 2, 3))
        n = 2 * k + 1
        deg = rng.choice((1, 2, 3))
        tsize = rng.randint(5, 9) if k < 3 else rng.randint(4, 6)
        T = set()
        while len(T) < tsize:
            T.add(Fr(rng.randint(-9, 9), rng.randint(1, 5)))
        T = sorted(T)
        g = random_form(rng, n, deg, rng.randint(2, 5))
        if trial % 5 == 0 and k >= 2:
            g = mp_mul(lin_M(n, k, 0, 1, 1), random_form(rng, n, deg - 1, 2)) if deg > 1 else lin_M(n, k, 0, 1, 1)
        if not g:
            continue
        deg = mp_deg(g)
        g2 = g2_of(g, k)
        if not g2:
            continue
        ms = None
        for cand in product(range(1, deg + 2), repeat=k):
            if spec_M(g2, k, cand) != {}:
                ms = cand
                break
        if ms is None:
            LOG.check(False, "2.3(a) failed to produce m")
            continue
        triples = [tuple(rng.sample(T, 3)) for _ in range(k)]
        Mtot = sum(ms)
        bad = 0
        okpts = totpts = 0
        for ev in product(T, repeat=k):
            if any(ev[i] in triples[i] for i in range(k)):
                bad += 1
                continue
            pt = []
            for i in range(k):
                a, b, c = triples[i]
                x = ms[i] * (a - c) * (ev[i] - b) / ((c - ev[i]) * (b - a))
                pt += [x, ms[i] - x]
            pt.append(Fr(-Mtot))
            totpts += 1
            okpts += sum(pt) == 0 and all(t != 0 for t in pt)
            if mp_eval(g, pt) == 0:
                bad += 1
        batch(okpts, totpts, "2.3(b): P(e) lies on H with nonzero coordinates whenever no e_i is in {a_i,b_i,c_i}")
        bound = (deg + 3 * k) * len(T) ** (k - 1)
        LOG.check(bad <= bound, "2.3(b) k=%d delta=%d |T|=%d: %d bad vectors <= %d" % (k, deg, len(T), bad, bound))
        stats["cases"] += 1
        maxratio = max(maxratio, Fr(bad, bound))
    # adversarial near-sharp case: k = 2, g = Z_1 - Z_3 (G = X_1 - X_2), equal triples, m = (1,1)
    for tsize in range(4, 14):
        T = [Fr(i) for i in range(tsize)]
        tri = (T[0], T[1], T[2])
        bad = 0
        for e1, e2 in product(T, repeat=2):
            if e1 in tri or e2 in tri:
                bad += 1
                continue
            x1 = (tri[0] - tri[2]) * (e1 - tri[1]) / ((tri[2] - e1) * (tri[1] - tri[0]))
            x2 = (tri[0] - tri[2]) * (e2 - tri[1]) / ((tri[2] - e2) * (tri[1] - tri[0]))
            bad += x1 == x2
        LOG.check(bad == 7 * tsize - 12 and bad <= 7 * tsize,
                  "2.3(b) adversarial: %d bad vectors = 7|T| - 12 <= (delta+3k)|T|^(k-1) = %d" % (bad, 7 * tsize))
        maxratio = max(maxratio, Fr(bad, 7 * tsize))
        stats["adversarial"] += 1
    # Schwartz-Zippel on product sets, including the extremal polynomial prod_t (X_1 - s_t)
    for _ in range(120):
        k = rng.choice((2, 3))
        deg = rng.randint(1, 3)
        sets = [sorted(rng.sample(range(-8, 9), rng.randint(deg, 6))) for _ in range(k)]
        smax = max(len(s) for s in sets)
        G = random_form(rng, k, deg, rng.randint(1, 4))
        if rng.random() < 0.3:
            G = mp_const(k, 1)
            for t in range(deg):
                G = mp_mul(G, mp_sub(mp_var(k, 0), mp_const(k, sets[0][t])))
        if not G:
            continue
        zeros = sum(mp_eval(G, pt) == 0 for pt in product(*sets))
        LOG.check(zeros <= mp_deg(G) * smax ** (k - 1), "Schwartz-Zippel on a product set")
        stats["sz"] += 1
    return stats, maxratio


def section5(rng):
    P = LOG.P
    P("")
    P("=" * 100)
    P("SECTION 5.  Proposition 2.3 (exceptional sets):  exact polynomial arithmetic and brute-force counts")
    n = sym_identities()
    P("   symbolic identities proved by expansion in Z[a,b,c,e,m]: %d (Pluecker, x - m, Moebius coefficients," % n)
    P("   determinant m(a-c)(b-a)(c-b), psi(b) = 0, psi(a) = m, psi(c) = infinity, second cross-ratio = -A_2)")
    sa, worst = part_a(rng)
    P("   (a): %d forms g of degree 1..3 in n = 3, 5, 7 variables (random and adversarial), %d forms in the ideal of H"
      % (sa["forms"], sa["on_H"]))
    P("        rejected; for every g some m in {1..delta+1}^k has G != 0; #bad m <= delta (delta+1)^(k-1) always,")
    P("        max ratio to that bound = %s (attained by g = Z_1+Z_2-Z_3-Z_4, for which {1..delta}^k fails entirely)" % worst)
    sb, mr = part_b(rng)
    P("   (b): %d random configurations (k = 1, 2, 3; |T| = 4..9; delta = 1..3): #bad vectors <= (delta+3k)|T|^(k-1);" % sb["cases"])
    P("        %d adversarial configurations with exactly 7|T| - 12 bad vectors against the bound 7|T|; max ratio %.4f;"
      % (sb["adversarial"], float(mr)))
    P("        Schwartz-Zippel on product sets: %d cases incl. the extremal prod (X_1 - s_t)" % sb["sz"])


# =============================================================================================== SECTION 6


def lam_of(d, D, three=False):
    """Lambda = D(D-1)(d + log2 D)  (or Lambda' with 3 log2 D); exact if D is a power of two."""
    w = 3 if three else 1
    if D & (D - 1) == 0:
        return Fr(D * (D - 1) * (d + w * (D.bit_length() - 1)))
    return D * (D - 1) * (d + w * math.log2(D))


def step1(d, Lam):
    m = 1
    while (m + 1) * (d - 1) < 2 * Lam + 3:
        m += 1
    A = (m + 1) * (d - 1)
    return m, A, Fr(d - 1, 16 * d ** (m + 2))


def k_float(eps, tau):
    return math.ceil(math.log(eps * eps / 2) / math.log1p(-float(tau)))


def k_exact(eps, tau):
    """Least k >= 1 with (1 - tau)^k <= eps^2/2, by exact integer comparison."""
    target = eps * eps / 2
    om = 1 - tau
    num, den = om.numerator, om.denominator

    def ok(k):
        return num ** k * target.denominator <= den ** k * target.numerator

    k = max(1, k_float(float(eps), tau) - 2)
    while k > 1 and ok(k - 1):
        k -= 1
    while not ok(k):
        k += 1
    return k


def step_checks(d, A, k, eps, Lam, label):
    """All algebraic inequalities of Steps 1-6 for exact rational eps, integers d, A, k."""
    e2 = eps * eps
    epp = e2 / 2
    dl = 1 - e2 / 4
    es = eps / (12 * k)
    T0 = 12 * k / eps  # (L4)
    res = [
        ("Step 1: eps in (0, 1/8]", 0 < eps <= Fr(1, 8)),
        ("Step 1: eps (3A + 2d + 2k) <= 1", eps * (3 * A + 2 * d + 2 * k) <= 1),
        ("Step 1: delta (1 - eps') - (1 - eps^2) = eps^2/4 + eps^4/8 > 0", dl * (1 - epp) - (1 - e2) == e2 / 4 + e2 * e2 / 8),
        ("Step 3: Markov, 1 - rho eps >= mean/L > 1 - eps^2 forces rho < eps", (dl * (1 - epp) - 1) / (-eps) < eps),
        ("Step 4: 6k (1/|T| + eps'') <= eps for |T| >= 12k/eps", 6 * k * (1 / T0 + es) <= eps),
        ("Step 4: eps'' = eps/(12k) <= eps/8", es <= eps / 8),
        ("Step 4: 1 - 2 eps >= 1 - sqrt(2 eps) and sqrt(2 eps) <= 1/2", (2 * eps) ** 2 <= 2 * eps <= Fr(1, 4)),
        ("Step 5: four (eps/8)-good differences give (eps/2); 2k cross-ratios give k eps/(d-1)", 4 * (eps / 8) == eps / 2 and 2 * k * (eps / 2) / (d - 1) == k * eps / (d - 1)),
        ("Step 5: (1-eps)L - eps h >= (1-eps)^2 h - eps h >= (1 - 3 eps) h", (1 - eps) ** 2 - eps >= 1 - 3 * eps),
        ("Step 5: A - 1 - eps > 0", A - 1 - eps > 0),
        ("Step 5: (A-1-eps)(1-3eps) - (1+eps) eps (d+k) >= A - 2", (A - 1 - eps) * (1 - 3 * eps) - (1 + eps) * eps * (d + k) >= A - 2),
        ("Step 5: 1 + eps <= 2 (constants -3 log M - 2 sum log m_j)", 1 + eps <= 2),
        ("Step 6: A - 2 - 2 Lambda >= 1", A - 2 - 2 * Lam >= 1),
    ]
    okc = sum(1 for _, c in res if c)
    for name, c in res:
        if not c:
            LOG.check(False, "%s: %s" % (label, name))
    LOG.nchecks += okc
    return len(res)


def checkj(P):
    table = [  # (d, D, Lambda, m, A, 1/tau, eps, n) as printed in the report, CHECK J
        (2, 1, 0.0, 2, 3, 2.56e2, 1.00e-4, 9.8e3),
        (2, 2, 6.0, 14, 15, 1.05e6, 1.26e-8, 7.8e7),
        (3, 2, 8.0, 9, 20, 1.42e6, 7.94e-9, 1.1e8),
        (5, 2, 12.0, 6, 28, 1.56e6, 7.94e-9, 1.2e8),
        (2, 3, 21.51, 46, 47, 4.50e15, 1.26e-18, 7.5e17),
    ]
    P("   CHECK J reproduced independently (largest eps = 10^(-j/10) with eps(3A + 2d + 2k(eps)) <= 1):")
    P("   %-7s %-8s %-4s %-4s %-11s %-11s %-12s %-s" % ("(d,D)", "Lambda", "m", "A", "1/tau", "eps", "n = 2k+1", "report"))
    for d, D, LamR, mR, AR, itR, epsR, nR in table:
        Lam = lam_of(d, D)
        m, A, tau = step1(d, Lam)
        j = 10
        while True:
            eps = 10.0 ** (-j / 10.0)
            k = k_float(eps, tau)
            if eps * (3 * A + 2 * d + 2 * k) <= 1:
                break
            j += 1
        n = 2 * k + 1
        # the report prints 1/tau and eps to 3 significant figures and n to 2
        same = lambda x, y, fmt: (fmt % x) == (fmt % y)
        LOG.check(abs(float(Lam) - LamR) < 0.006 and m == mR and A == AR and same(1 / float(tau), itR, "%.2e")
                  and same(eps, epsR, "%.2e") and same(float(n), nR, "%.1e"),
                  "CHECK J row (%d,%d): Lambda=%.2f m=%d A=%d 1/tau=%.3g eps=%.3g n=%.3g" % (d, D, float(Lam), m, A, 1 / float(tau), eps, n))
        P("   (%d,%d)   %-8.2f %-4d %-4d %-11.3e %-11.3e %-12.3e (%g, %d, %d, %.3g, %.3g, %.2g)"
          % (d, D, float(Lam), m, A, 1 / float(tau), eps, n, LamR, mR, AR, itR, epsR, nR))


def w_identity():
    """Theorem W, step (4): with X = Y + c2,
    (A-(1+e)Y)(1-3e) - (1+e)eY - (1+e)e(Dk) - (1+e)c2  =  A - X - 3eA - e c2 - (1+e)e(Dk) + eY(1+2e)."""
    nv = 5
    A, e, Y, c2, Dk = (mp_var(nv, i) for i in range(5))
    one = mp_const(nv, 1)
    ope = mp_add(one, e)
    lhs = mp_sub(mp_sub(mp_sub(mp_mul(mp_sub(A, mp_mul(ope, Y)), mp_sub(one, mp_scale(e, 3))), mp_prod(ope, e, Y)),
                        mp_prod(ope, e, Dk)), mp_mul(ope, c2))
    rhs = mp_sub(mp_sub(mp_sub(mp_sub(A, mp_add(Y, c2)), mp_scale(mp_mul(e, A), 3)), mp_mul(e, c2)), mp_prod(ope, e, Dk))
    rhs = mp_add(rhs, mp_prod(e, Y, mp_add(one, mp_scale(e, 2))))
    return mp_sub(lhs, rhs) == {}


def section6(rng):
    P = LOG.P
    P("")
    P("=" * 100)
    P("SECTION 6.  Constants and inequalities of Theorem V (Steps 0-6), Theorem V', Theorem W; Props E, F, G")
    checkj(P)
    # exact instances
    P("   exact instances (k = least integer with (1-tau)^k <= eps^2/2, by integer arithmetic):")
    for d, D, N in ((2, 1, 10000), (3, 1, 10000), (4, 1, 20000), (5, 1, 40000), (2, 1, 10 ** 6)):
        Lam = lam_of(d, D)
        m, A, tau = step1(d, Lam)
        eps = Fr(1, N)
        k = k_exact(eps, tau)
        om = 1 - tau
        LOG.check(om ** k <= eps * eps / 2 < om ** (k - 1), "k(eps) exact for (d,D)=(%d,%d)" % (d, D))
        LOG.check(k == k_float(float(eps), tau), "ceil(log(eps^2/2)/log(1-tau)) equals the exact k")
        nn = step_checks(d, A, k, eps, Lam, "(d,D)=(%d,%d) eps=1/%d" % (d, D, N))
        P("     (d,D)=(%d,%d): m=%d A=%d tau=%s eps=1/%d k=%d n=%d eps(3A+2d+2k)=%.6f  -> %d inequalities hold exactly"
          % (d, D, m, A, tau, N, k, 2 * k + 1, float(eps * (3 * A + 2 * d + 2 * k)), nn))
    # random parameter sets: eps = 2^-j with j minimal, and the integer k := ceil(0.6932 (2j+1)/tau) >= k(eps).
    # Rigorous without floating point: (1-tau)^k <= exp(-tau k) <= exp(-0.6932 (2j+1)) < 2^-(2j+1) = eps^2/2,
    # because 0.6932 > log 2.  All inequalities of Steps 1-6 are monotone in k, so they hold for k(eps) as well.
    cnt = tot = 0
    maxm = 0
    LOG.check(math.log(2.0) < 0.6932, "0.6932 > log 2")
    for _ in range(700):
        d = rng.randint(2, 8)
        D = rng.randint(1, 8)
        Lam = lam_of(d, D, three=rng.random() < 0.5)  # Lambda (Theorem V) or Lambda' (Theorem V')
        m, A, tau = step1(d, Lam)
        maxm = max(maxm, m)
        j = max(3, tau.denominator.bit_length() - tau.numerator.bit_length() - 2)
        while True:
            q = Fr(6932, 10000) * (2 * j + 1) / tau
            k = -((-q.numerator) // q.denominator)
            if Fr(1, 2 ** j) * (3 * A + 2 * d + 2 * k) <= 1:
                break
            j += 1
        eps = Fr(1, 2 ** j)
        LOG.check(k * tau >= Fr(6932, 10000) * (2 * j + 1), "k tau >= 0.6932 (2j+1), hence (1-tau)^k <= eps^2/2")
        tot += step_checks(d, A, k, eps, Lam, "random d=%d D=%d" % (d, D))
        cnt += 1
    P("   random parameter sets: %d (d in 2..8, D in 1..8, Lambda and Lambda'; depths m up to %d): %d exact inequalities hold"
      % (cnt, maxm, tot))
    # Step 3 Markov on random distributions
    ok = n3 = 0
    for _ in range(400):
        eps = Fr(1, rng.randint(8, 60))
        nvals = rng.randint(5, 60)
        vals = [Fr(1) if rng.random() < 0.97 else Fr(rng.randint(0, 100), 100) for _ in range(nvals)]
        if sum(vals) / nvals > 1 - eps * eps:
            n3 += 1
            ok += Fr(sum(1 for v in vals if v < 1 - eps), nvals) < eps
    batch(ok, n3, "Step 3: mean F > (1-eps^2)L and F <= L imply #{F < (1-eps)L} < eps (random distributions)")
    # Theorem V' outline, item (3)
    ok = nv = 0
    for _ in range(400):
        eps = Fr(1, rng.randint(8, 10 ** 6))
        d = rng.randint(2, 9)
        m = rng.randint(1, 40)
        zeta = 16 / (eps * eps)
        kap = eps ** 4 / (64 * d ** (m + 1))
        epp = eps * eps / 2
        conds = [
            2 * zeta * kap * d ** m == eps * eps / (2 * d),  # points outside E_m at a place of Sigma'
            (1 - epp) / d - eps * eps / (2 * d) == (1 - eps * eps) / d,
            (1 - eps * eps) / d >= Fr(1, 2 * d),
            1 / zeta <= (eps * eps / 8) * (1 - eps),  # weight h/zeta of the complement of Sigma' against (eps^2/8) L, L >= (1-eps) h
            (1 - eps * eps / 8) - eps * eps / 8 == 1 - eps * eps / 4,  # Sigma n Sigma' is a (1 - eps^2/4)-slice
            (1 - eps * eps / 4) * (1 - epp) > 1 - eps * eps,
            kap <= 1,
        ]
        nv += len(conds)
        ok += sum(conds)
    batch(ok, nv, "Theorem V' outline (3): 2 zeta kappa d^m = eps^2/(2d); level-1 counts > (1-eps^2)|T'|/d >= |T'|/(2d); slice")
    P("   Theorem V' outline, item (3): %d exact identities/inequalities (zeta = 16/eps^2, kappa = eps^4/(64 d^(m+1)))" % nv)
    # Theorem W
    LOG.check(w_identity(), "Theorem W: symbolic identity for the coefficient of h_crit")
    ok = nw = 0
    for _ in range(600):
        d = rng.randint(2, 7)
        D = rng.choice((1, 2, 4, 8))
        lg = D.bit_length() - 1
        Y = D * d * (d - 1)
        c2 = 4 * D * (D - 1) * lg
        X = Y + c2
        A = X + 2 + rng.randint(0, 50)
        k = rng.randint(1, 10 ** 7)
        den = 3 * A + X + 2 * D * k
        eps = min(Fr(1, 8), Fr(1, den + rng.randint(0, den)))
        br = (A - (1 + eps) * Y) * (1 - 3 * eps) - (1 + eps) * eps * Y - (1 + eps) * eps * D * k - (1 + eps) * c2
        conds = [eps * den <= 1, br >= A - X - eps * den, A - X - eps * den >= 1, A - (1 + eps) * Y >= 1, c2 <= X]
        nw += len(conds)
        ok += sum(conds)
    batch(ok, nw, "Theorem W: (A-(1+e)Y)(1-3e) - (1+e)eY - (1+e)eDk - (1+e)c2 >= A - X - e(3A+X+2Dk) >= 1")
    P("   Theorem W: symbolic identity for the h_crit-coefficient proved; %d exact inequalities on random (d,D,A,k,eps)" % nw)
    # Propositions E, F, G (referee's replacements)
    ok = ne = 0
    for _ in range(500):
        d = rng.randint(2, 9)
        xi = Fr(1, rng.randint(2, 4000))
        sstar = rng.randint(1, 40)
        theta = xi / (4 * sstar)
        m = 1
        while Fr(2, d ** m) > xi / 16:
            m += 1
        N0 = 1 + -((-16 * (d - 1) * m) // xi)  # 1 + ceil(16 (d-1) m / xi)
        kap = min(Fr(1, 2), theta / (2 * d * d), xi / (16 * (8 * d ** m + 8)))
        bracket = -xi / 2 + Fr(2, d ** m) + Fr((d - 1) * m, N0 - 1) + (8 * d ** m + 8) * kap
        conds = [
            bracket <= -5 * xi / 16,
            2 * kap / theta <= Fr(1, d * d),  # lambda_v(t) <= g_v/d^2 at the places of V_0
            Fr(3, 4) * xi - xi / 4 == xi / 2,
            sstar * theta == xi / 4,
            Fr(N0, N0 - 1) <= 2,
        ]
        ne += len(conds)
        ok += sum(conds)
    batch(ok, ne, "Prop E: bracket -xi/2 + 2 d^-m + (d-1)m/(N-1) + (8 d^m + 8) kappa <= -5 xi/16 with the stated constants")
    # type I places of Prop F: exhaustive integer check of Delta_v >= N^2/(32(d-1))
    ok = nf_ = 0
    for d in (2, 3, 4):
        for N in range(4, 33 if d < 4 else 25):
            for Nin in range(-((-3 * N) // 4), N + 1):
                for comp in _comps0(Nin, d):
                    if min(comp) * 2 * d > N:
                        continue  # balanced
                    s2 = sum(x * x for x in comp)
                    for mp in (1, 2, 6):
                        Delta = (d - Fr(d, d ** mp)) * (s2 - Fr(Nin * Nin, d))
                        nf_ += 1
                        ok += Delta >= Fr(N * N, 32 * (d - 1))
    batch(ok, nf_, "Prop F: unbalanced place with N_in >= 3N/4 has Delta_v >= N^2/(32(d-1)) (exhaustive)")
    ok = ng = 0
    for _ in range(300):
        d = rng.randint(2, 9)
        N = rng.randint(d, 60)
        epsn = rng.choice((Fr(1, 3), Fr(1, 2), Fr(1, 10), Fr(1, 50)))
        comp = _random_comp(rng, N, d)
        if min(comp) * d <= (1 - epsn) * N:
            ng += 1
            ok += sum(x * x for x in comp) >= N * N * (Fr(1, d) + epsn * epsn / (d * (d - 1)))
    batch(ok, ng, "Lemma C: some n_j <= (1-eps)N/d implies sum n_j^2 >= N^2 (1/d + eps^2/(d(d-1)))")
    ok = nq = 0
    for _ in range(300):
        d = rng.randint(2, 9)
        eps = Fr(1, rng.randint(2, 10 ** 5))
        dl = Fr(rng.randint(1, 999), 1000)
        e0 = eps / (d - 1)
        e1, e2 = e0 / 4, e0 / 8
        xi = eps * e1 / 8
        conds = [
            2 * (e0 / 16) + e0 / 8 + 4 * e2 + e1 == e0,  # Prop G: 2 xi h + 6 log 2 + 4 eps_2 h + eps_1 h <= eps_0 h
            xi <= e0 / 16,
            4 * (eps * e1 / 8) / e1 == eps / 2,  # Markov on q~
            (eps * e2 / 4) * 2 / e2 == eps / 2,  # points of large height
            5 * (1 - dl) / 12 <= (1 - dl) * (1 - (1 - dl) / (384 * (d - 1))),  # Prop F: five terms against (1-delta) L
        ]
        nq += len(conds)
        ok += sum(conds)
    batch(ok, nq, "Props F, G: bookkeeping of the constants")
    P("   referee's Props E, F, G: %d + %d + %d + %d exact checks of the constant bookkeeping" % (ne, nf_, ng, nq))


def _comps0(N, parts):
    if parts == 1:
        yield (N,)
        return
    for first in range(N + 1):
        for rest in _comps0(N - first, parts - 1):
            yield (first,) + rest


def _random_comp(rng, N, parts):
    cuts = sorted(rng.randint(0, N) for _ in range(parts - 1))
    xs = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, parts - 1)] + [N - cuts[-1]] if parts > 1 else [N]
    return xs


# =============================================================================================== SECTION 7


def lemma_A_finite(rng):
    ok = tot = 0
    exact_cnt = 0
    for _ in range(6000):
        p = rng.choice((2, 3, 5, 7, 11, 13))
        d = rng.choice((2, 3, 4, 5, 6))

        def rnd(lo, hi):
            a = rng.randint(1, 60)
            while a % p == 0:
                a = rng.randint(1, 60)
            b = rng.randint(1, 60)
            while b % p == 0:
                b = rng.randint(1, 60)
            return Fr(rng.choice((-1, 1)) * a, b) * Fr(p) ** rng.randint(lo, hi)

        c = rnd(-8, 3)
        G = Fr(max(0, -loc.vp_frac(c, p)), d)  # g_v in units of log p
        x, y = rnd(-6, 3), rnd(-6, 3)
        if rng.random() < 0.3:  # points near the tree: z^d close to -c
            y = x + rnd(0, 6)
        depth = {2: 8, 3: 5, 4: 4, 5: 3, 6: 3}[d]  # d^depth <= 256: exact rationals stay small
        lx, ex = loc.lambda_hat_p(x, c, d, p, depth)
        ly, ey = loc.lambda_hat_p(y, c, d, p, depth)
        l0, e0 = loc.lambda_hat_p(0, c, d, p, depth)
        vx = -loc.vp_frac(x, p)
        conds = [
            (lx == vx and ex) if vx > G else True,  # (A1)(i)   |x| > R  =>  lambda(x) = log|x|
            max(0, vx) <= lx + G,  # (A1)(iv)
            (l0 == G) if G > 0 else (l0 == 0),  # (A1)(iii) lambda(0) = g_v at every finite place
            (lx <= G) if vx <= G else (lx > G),  # E = D(0,R) = {lambda <= g_v}
            True if x == y else (-loc.vp_frac(x - y, p) <= G + max(lx, ly)),  # (A3)
        ]
        if ex:
            lfx, efx = loc.lambda_hat_p(x ** d + c, c, d, p, depth)
            conds.append(efx and lfx == d * lx)  # lambda(f(x)) = d lambda(x)
            exact_cnt += 1
        tot += len(conds)
        ok += sum(conds)
    batch(ok, tot, "Lemma A at finite places (all residue characteristics, incl. p | d): exact local heights")
    return tot, exact_cnt


def lemma_A_arch(rng):
    ok = tot = 0
    worst_iv = 0.0
    worst_ii = 0.0
    for _ in range(4000):
        d = rng.choice((2, 3, 4, 5))
        mod = math.exp(rng.uniform(math.log(1e-2), math.log(1e3)))
        if rng.random() < 0.2:
            mod = 2.0 ** (d / (d - 1.0)) * math.exp(rng.uniform(-0.2, 0.2))  # near the case split of (A2)(iv)
        c = cmath.rect(mod, rng.uniform(0, 2 * math.pi)) if rng.random() < 0.7 else complex(rng.choice((-1, 1)) * mod)
        R = max(1.0, abs(c)) ** (1.0 / d)
        g = math.log(R)
        zs = [cmath.rect(math.exp(rng.uniform(math.log(1e-2), math.log(1e4))), rng.uniform(0, 2 * math.pi)) for _ in range(2)]
        zs.append(cmath.rect(2 * R * (1 + rng.uniform(0, 0.5)), rng.uniform(0, 2 * math.pi)))
        lam = [nf.escape_rate(c, d, z) for z in zs]
        l0 = nf.escape_rate(c, d, 0j)
        tol = 1e-9
        conds = [abs(l0 - g) <= LOG2 / (d - 1) + tol]  # (A2)(iv)
        worst_iv = max(worst_iv, abs(l0 - g) * (d - 1) / LOG2)
        for z, lz in zip(zs, lam):
            conds.append(lz <= math.log(max(abs(z), R)) + LOG2 / (d - 1) + tol)  # (i)
            if abs(z) >= 2 * R:
                conds.append(lz >= math.log(abs(z)) - math.log(4.0 / 3.0) / (d - 1) - tol)  # (ii)
                worst_ii = max(worst_ii, (math.log(abs(z)) - lz) * (d - 1) / math.log(4.0 / 3.0))
            conds.append(max(0.0, math.log(abs(z))) <= lz + g + LOG2 + tol)  # (iii)
        for i, j in ((0, 1), (0, 2), (1, 2)):
            conds.append(math.log(abs(zs[i] - zs[j])) <= g + 2 * LOG2 + max(lam[i], lam[j]) + tol)  # (A3)
        tot += len(conds)
        ok += sum(conds)
    batch(ok, tot, "Lemma A at the archimedean place (escape rates to 1e-15)")
    return tot, worst_iv, worst_ii


def lemma_D2(rng):
    ok = tot = 0
    worst = 0.0
    for _ in range(700):
        d = rng.choice((2, 3, 4, 5))
        mod = (2.0 ** d) * math.exp(rng.uniform(0, 6))
        c = cmath.rect(mod, rng.uniform(0, 2 * math.pi))
        R = mod ** (1.0 / d)

        def roots(w):
            r = abs(w) ** (1.0 / d)
            th = cmath.phase(w) / d
            return [cmath.rect(r, th + 2 * math.pi * j / d) for j in range(d)]

        f = lambda z: z ** d + c
        sig = [s for rho in roots(-c) for s in roots(rho - c)]
        rad = (4.0 ** d / d ** 2) * R ** (3 - 2 * d)
        scale = R ** (3 - 2 * d) / d ** 2
        for _ in range(12):
            s0 = rng.choice(sig)
            z = s0 + cmath.rect(rng.uniform(0, 3.5) * scale, rng.uniform(0, 2 * math.pi))
            if abs(f(f(z))) <= 2 * R:
                dist = min(abs(z - s) for s in sig)
                tot += 1
                ok += dist <= rad * (1 + 1e-9)
                worst = max(worst, dist / rad)
            else:
                tot += 1
                ok += nf.escape_rate(c, d, z) > math.log(1.5 * R) / d ** 2 - 1e-12
        # the elementary lemma: P = z^d - w, sigma the closest root: |z - sigma| <= 2^(d-1) |P(z)| / (d rho^(d-1))
        w = cmath.rect(math.exp(rng.uniform(-3, 6)), rng.uniform(0, 2 * math.pi))
        rr = abs(w) ** (1.0 / d)
        for _ in range(6):
            z = cmath.rect(rr * math.exp(rng.uniform(-2, 2)), rng.uniform(0, 2 * math.pi))
            dist = min(abs(z - s) for s in roots(w))
            tot += 1
            ok += dist <= 2 ** (d - 1) * abs(z ** d - w) / (d * rr ** (d - 1)) * (1 + 1e-9) + 1e-300
    batch(ok, tot, "Lemma D2 (archimedean clustering) and its root-distance lemma")
    return tot, worst


def tree_phi(points, d, m):
    """Sum over ordered pairs x != y of log|x-y|/g_v for points given by their addresses in the d-ary tree
    (tuples of length >= m); points in a common level-m disk are put at the maximal distance r_m."""
    tot = 0
    for x, y in combinations(points, 2):
        j = 0
        while j < m and x[j] == y[j]:
            j += 1
        tot += 2 * (1 - j * (d - 1))
    return tot


def lemma_C_bound(N, n1, d, m):
    return N * N - (d - Fr(d, d ** m)) * sum(x * x for x in n1) + ((d - 1) * m - 1) * N


def lemma_C_abstract(rng):
    ok = tot = 0
    eqc = 0
    # exhaustive small cases: all subsets of the leaves at depth m + 1
    for d, m in ((2, 1), (2, 2), (3, 1)):
        leaves = list(product(range(d), repeat=m + 1))
        for mask in range(1, 1 << len(leaves)):
            S = [leaves[i] for i in range(len(leaves)) if mask >> i & 1]
            n1 = Counter(x[0] for x in S).values()
            N = len(S)
            phi = tree_phi(S, d, m)
            b = lemma_C_bound(N, n1, d, m)
            tot += 2
            ok += (phi <= b) + (b <= Fr(N * N, d ** m) + ((d - 1) * m - 1) * N)
    # random larger cases, with the refined bound when a level-1 disk is under-populated
    for _ in range(1500):
        d = rng.choice((2, 3, 4, 5))
        m = rng.randint(1, 4)
        depth = m + rng.randint(0, 2)
        N = rng.randint(2, 40)
        S = set()
        bias = [0.02 + rng.random() ** 2 for _ in range(d)]
        for _ in range(4 * N):  # bounded number of draws (no coupon-collector loop); duplicates are dropped
            if len(S) >= N:
                break
            first = rng.choices(range(d), weights=bias)[0]
            S.add((first,) + tuple(rng.randrange(d) for _ in range(depth - 1)))
        S = sorted(S)
        N = len(S)
        if N < 2:
            continue
        cnt = Counter(x[0] for x in S)
        n1 = [cnt.get(j, 0) for j in range(d)]
        phi = tree_phi(S, d, m)
        tot += 1
        ok += phi <= lemma_C_bound(N, n1, d, m)
        for epsn in (Fr(1, 2), Fr(1, 3), Fr(1, 10)):
            if min(n1) * d <= (1 - epsn) * N:
                tot += 1
                ok += phi <= N * N * (Fr(1, d ** m) - (1 - Fr(1, d ** m)) * epsn * epsn / (d - 1)) + (d - 1) * m * N
    # equality: one point in every level-m disk
    for d in (2, 3, 4):
        for m in (1, 2, 3):
            S = list(product(range(d), repeat=m))
            phi = tree_phi(S, d, m)
            tot += 1
            ok += phi == (d - 1) * m * d ** m == lemma_C_bound(len(S), [d ** (m - 1)] * d, d, m)
            eqc += 1
    batch(ok, tot, "Lemma C (energy bound on the tree): exhaustive small cases, random cases, equality for uniform sets")
    return tot, eqc


_census_cache = {}
STATS_C = {"mixed": 0, "out": 0, "pts": 0, "maxratio": -1e9, "maxin": -1e9}


def census_rationals(p, d, k, m, extra=1):
    key = (p, d, k, m, extra)
    if key not in _census_cache:
        F = LocalNF("eis", p)
        c = F.const(Fr(-1, p ** (k * d)))
        L = k * m * (d - 1) + extra
        pts = loc.census_bruteforce(F, d, c, m, k, L)
        table = loc.digit_table(F, k, L)
        _census_cache[key] = (c[0], [(t, loc.grid_point(F, t, k, table)[0]) for t in pts])
    return _census_cache[key]


def lemma_C_padic(rng):
    """Lemma C on K_v-rational census points, and Lemmas C', C'' on rational point sets with points outside E_m
    (exact local heights), f = z^d - p^(-kd) over Q_p, p not dividing d."""
    ok = tot = 0
    nsets = 0
    configs = [(3, 2, 1, 3), (3, 2, 2, 2), (5, 2, 1, 3), (7, 3, 1, 2), (5, 4, 1, 1), (13, 3, 1, 2), (3, 4, 1, 2), (7, 2, 1, 3)]
    for p, d, k, m in configs:
        c, pts = census_rationals(p, d, k, m)
        L1 = k * (d - 1)
        for _ in range(60):
            N = rng.randint(2, min(30, len(pts)))
            S = rng.sample(pts, N)
            phi = 0
            for (ta, xa), (tb, xb) in combinations(S, 2):
                i = first_diff(ta, tb)
                phi += 2 * Fr(k - i, k)  # log|x-y|/g_v = (k - i)/k
            cnt = Counter(t[:L1] for t, _ in S)
            bnd = lemma_C_bound(N, cnt.values(), d, m)
            tot += 1
            ok += phi <= bnd
            nsets += 1
            if bnd > 0:
                STATS_C["maxin"] = max(STATS_C["maxin"], float(phi / bnd))
        # sets with points outside E_m
        for _ in range(60):
            S = set(x for _, x in rng.sample(pts, rng.randint(1, min(12, len(pts)))))
            for _ in range(rng.randint(1, 10)):
                base = rng.choice(pts)[1]
                S.add(base + Fr(rng.randint(1, p * p), 1) * Fr(p) ** rng.randint(-k - 1, k * m * (d - 1)))
            for _ in range(rng.randint(0, 6)):
                S.add(Fr(rng.randint(-50, 50), rng.randint(1, 50)) * Fr(p) ** rng.randint(-k - 3, 2))
            S.discard(Fr(0))
            S = sorted(S)
            N = len(S)
            if N < 2:
                continue
            G = k  # g_v in units of log p
            inside, lam_out = [], []
            good = True
            for x in S:
                w = x
                for _ in range(m):
                    w = w ** d + c
                if w == 0 or d * loc.vp_frac(w, p) >= loc.vp_frac(c, p):
                    inside.append(x)
                else:
                    lv, ex = loc.lambda_hat_p(x, c, d, p, m)
                    good &= ex and lv > Fr(G, d ** m)  # E_m = {lambda <= g_v / d^m}
                    lam_out.append(lv)
            Nin = len(inside)
            a_low = sum(lam_out, Fr(0)) / N
            # level-1 classes of the inside points: |x - y| < R
            reps, sizes = [], []
            for x in inside:
                for i, r in enumerate(reps):
                    if x == r or loc.vp_frac(x - r, p) > -k:
                        sizes[i] += 1
                        break
                else:
                    reps.append(x)
                    sizes.append(1)
            lhs = sum(2 * Fr(-loc.vp_frac(x - y, p)) for x, y in combinations(S, 2))
            rhs = G * lemma_C_bound(Nin, sizes, d, m) + 2 * N * (N - Nin) * G + 2 * (N - 1) * N * a_low
            rhs2 = N * N * (Fr(G, d ** m) + (2 * d ** m + 2) * a_low) + (d - 1) * m * N * G
            conds = [good, len(reps) <= d, lhs <= rhs, lhs <= rhs2, (N - Nin) * G <= d ** m * N * a_low]
            tot += len(conds)
            ok += sum(conds)
            nsets += 1
            STATS_C["mixed"] += 1
            STATS_C["out"] += N - Nin
            STATS_C["pts"] += N
            if rhs > 0:
                STATS_C["maxratio"] = max(STATS_C["maxratio"], float(lhs / rhs))
    batch(ok, tot, "Lemmas B, C, C', C'' on exact p-adic point sets (inside and outside E_m)")
    return tot, nsets


def frac_sqrt(x):
    return Fr(isqrt(x.numerator), isqrt(x.denominator))


def closure_T(c, seeds):
    f = lambda z: z * z + c
    T = set(seeds)
    for _ in range(8):
        new = set()
        for y in T:
            new.add(-y)
            new.add(f(y))
            w = y - c
            if nf.is_square_frac(w):
                r = frac_sqrt(w)
                new.add(r)
                new.add(-r)
        if new <= T:
            break
        T |= new
    return sorted(T)


def is_preperiodic(x, c, bound=14):
    seen = set()
    for _ in range(bound):
        if x in seen:
            return True
        if x.denominator.bit_length() > 4000:
            return False
        seen.add(x)
        x = x * x + c
    return x in seen


def prime_support(x):
    f1, c1 = nf.factorize(x.numerator)
    f2, c2 = nf.factorize(x.denominator)
    assert c1 and c2
    return set(f1) | set(f2)


def real_data(rng):
    """Rational preperiodic points of z^2 + c: the 3-cycle family and the family with rational fixed points and
    rational 2-cycles.  Per parameter: T = closure of the seeds under negation, f and rational preimages."""
    params = []
    seen_c = set()
    for a in range(-13, 14):
        for b in range(1, 12):
            if a == 0 or gcd(abs(a), b) != 1 or a == -b:
                continue
            t = Fr(a, b)
            den = 2 * t * (t + 1)
            x1 = (t ** 3 + 2 * t ** 2 + t + 1) / den
            x2 = (t ** 3 - t - 1) / den
            x3 = -(t ** 3 + 2 * t ** 2 + 3 * t + 1) / den
            c = -(t ** 6 + 2 * t ** 5 + 4 * t ** 4 + 8 * t ** 3 + 9 * t ** 2 + 4 * t + 1) / (4 * t ** 2 * (t + 1) ** 2)
            LOG.check(x1 * x1 + c == x2 and x2 * x2 + c == x3 and x3 * x3 + c == x1, "3-cycle parametrisation at tau=%s" % t)
            if c not in seen_c:
                seen_c.add(c)
                params.append(("3-cycle", c, [x1, x2, x3]))
    for a in range(2, 16):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            s = Fr(a, b)
            c = -(s ** 4 + s ** 2 + 1) / (4 * s ** 2)
            rho, sig = s + 1 / s, s - 1 / s
            fx = [Fr(1, 2) + rho / 2, Fr(1, 2) - rho / 2]
            cyc = [Fr(-1, 2) + sig / 2, Fr(-1, 2) - sig / 2]
            LOG.check(all(z * z + c == z for z in fx) and cyc[0] ** 2 + c == cyc[1] and cyc[1] ** 2 + c == cyc[0],
                      "fixed points and 2-cycle parametrisation at s=%s" % s)
            if c not in seen_c:
                seen_c.add(c)
                params.append(("fix+2cyc", c, fx + cyc))
    st = Counter()
    ok = tot = 0
    max_j = 0
    max_gain = Fr(0)
    worst_h = -1e9
    sizes = Counter()
    for fam, c, seeds in params:
        T = closure_T(c, seeds)
        N = len(T)
        sizes[N] += 1
        st["params"] += 1
        conds = [all(is_preperiodic(t, c) for t in T)]
        # --- all finite places at once: |x - y|_p <= max(1,|c|_p)^(1/2), i.e. den(x-y)^2 | den(c)       (A3)
        for x, y in combinations(T, 2):
            conds.append(c.denominator % (x - y).denominator ** 2 == 0)
            # archimedean (A3): |x - y| <= 4 R
            conds.append((x - y) ** 4 <= 256 * max(Fr(1), c * c))
        conds += [t ** 4 <= 16 * max(Fr(1), c * c) and c.denominator % t.denominator ** 2 == 0 for t in T]
        # --- global: h(x - y) <= h_crit + 3 log 2
        hcrit = 0.5 * math.log(c.denominator) + nf.escape_rate(complex(float(c)), 2)
        for x, y in combinations(T, 2):
            dd = x - y
            hh = math.log(max(abs(dd.numerator), dd.denominator))
            worst_h = max(worst_h, hh - hcrit - 3 * LOG2)
            conds.append(hh <= hcrit + 3 * LOG2 + 1e-9)
        st["pairs"] += N * (N - 1) // 2
        fc, comp = nf.factorize(c.denominator)
        assert comp
        for p in sorted(fc):
            vc = -fc[p]
            if p == 2:
                # wild place: (D1) with d = 2: T lies in E_2, at most 4 classes at radius R^-1 |2|^-2
                conds.append(vc % 2 == 0)
                k = -vc // 2
                classes = []
                for t in T:
                    for r in classes:
                        if t == r or loc.vp_frac(t - r, 2) >= k - 2:
                            break
                    else:
                        classes.append(t)
                conds.append(len(classes) <= 4)
                st["wild"] += 1
                continue
            st["tame_places"] += 1
            conds.append(vc % 2 == 0)  # K_v-points in the filled Julia set force d | v(c)
            k = -vc // 2
            conds += [loc.vp_frac(t, p) == -k for t in T]  # |t|_v = R
            jj = {}
            for x, y in combinations(T, 2):
                v = loc.vp_frac(x - y, p) + k
                conds.append(v >= 0 and v % k == 0)  # log|x-y|_v = (1 - j) g_v, j a nonnegative integer (Lemma B5)
                jj[(x, y)] = jj[(y, x)] = v // k
                max_j = max(max_j, v // k)
            # level-1 classes
            cls = [[T[0]]]
            for t in T[1:]:
                for cl in cls:
                    if jj[(t, cl[0])] >= 1:
                        cl.append(t)
                        break
                else:
                    cls.append([t])
            conds.append(len(cls) == 2 and len(cls[0]) == len(cls[1]))  # z -> -z swaps the two level-1 disks
            n1 = [len(cl) for cl in cls]
            phi = sum(2 * (1 - jj[(x, y)]) for x, y in combinations(T, 2))
            for m in range(1, 6):
                conds.append(phi <= lemma_C_bound(N, n1, 2, m))  # Lemma C with S = T (T lies in E_m for all m)
            # Step 5 at this place: A_1 = (a-c')(e-b)/((c'-e)(b-a)), A_2 = 1 - A_1, a,b in one disk, c',e in the other
            if len(cls) == 2:
                quads = 0
                for a, b in combinations(cls[0], 2):
                    for cc, e in combinations(cls[1], 2):
                        A1 = (a - cc) * (e - b) / ((cc - e) * (b - a))
                        A2 = 1 - A1
                        gain = jj[(a, b)] + jj[(cc, e)]
                        conds.append(A2 == (a - e) * (b - cc) / ((cc - e) * (b - a)))
                        conds.append(-loc.vp_frac(A1, p) == gain * k and -loc.vp_frac(A2, p) == gain * k)
                        conds.append(gain * k >= 2 * k and gain * k - 1 >= 1)  # gain >= 2 g_v; gain - N_v >= log p
                        max_gain = max(max_gain, Fr(gain))
                        quads += 1
                st["quads"] += quads
        # --- Step 5 bookkeeping on an actual point P = (x, m1 - x, -m1), x = m1 A_1  (k = 1, n = 3)
        if N >= 4:
            for _ in range(3):
                a, b, cc, e = rng.sample(T, 4)
                m1 = rng.choice((1, 2, 3, 6))
                A1 = (a - cc) * (e - b) / ((cc - e) * (b - a))
                A2 = 1 - A1
                Pt = [m1 * A1, m1 * A2, Fr(-m1)]
                conds.append(sum(Pt) == 0 and all(t != 0 for t in Pt))
                lc = 1
                for t in Pt:
                    lc = lc * t.denominator // gcd(lc, t.denominator)
                ints = [int(t * lc) for t in Pt]
                g0 = gcd(gcd(abs(ints[0]), abs(ints[1])), abs(ints[2]))
                ints = [t // g0 for t in ints]
                hP = math.log(max(abs(t) for t in ints))
                supp = set()
                for t in ints:
                    supp |= set(nf.factorize(t)[0])
                IP = set(q for q in supp if len(set(loc.vp_int(t, q) for t in ints)) > 1)
                # h(P) = sum_v eta_v(P)
                eta = math.log(max(abs(float(t)) for t in Pt))
                for q in prime_support(Pt[0]) | prime_support(Pt[1]) | prime_support(Pt[2]):
                    eta += max(-loc.vp_frac(t, q) for t in Pt) * math.log(q)
                conds.append(abs(eta - hP) <= 1e-9 * max(1.0, hP))
                # I(P) outside S_1 (primes of m1) is contained in the supports of A_1, A_2
                S1 = set(nf.factorize(m1)[0])
                conds.append(IP - S1 <= prime_support(A1) | prime_support(A2))
                # at a good odd prime outside S_1 every coordinate is integral up to scaling: eta_v >= 0
                conds.append(all(max(-loc.vp_frac(t, q) for t in Pt) >= 0 for q in IP - S1))
                st["points"] += 1
        tot += len(conds)
        ok += sum(conds)
    batch(ok, tot, "rational preperiodic points of z^2 + c: Lemmas A, B, C, D1, (86)-type bound and Step 5 accounting")
    return st, tot, max_j, max_gain, worst_h, sizes


def northcott_count(rng):
    """The explicit Northcott count used in Prop E:  #{x : [Q(x):Q] = n, h(x) <= H} <= n (2^(n+1) e^(nH) + 1)^(n+1)."""
    ok = tot = 0
    rows = []
    for H in (0.0, 0.5, 1.0, 2.0, 3.0):
        B = int(math.floor(math.exp(H) * (1 + 1e-12)))
        cnt1 = 1  # x = 0
        for b in range(1, B + 1):
            for a in range(1, B + 1):
                if gcd(a, b) == 1:
                    cnt1 += 2
        bound1 = (4 * math.exp(H) + 1) ** 2
        tot += 1
        ok += cnt1 <= bound1
        # quadratic irrationals: primitive irreducible a x^2 + b x + c, a > 0, Mahler measure <= e^(2H)
        Mb = math.exp(2 * H)
        cnt2 = 0
        if H <= 1.0:
            A0 = int(math.floor(Mb * (1 + 1e-12)))
            for a in range(1, A0 + 1):
                for b in range(-2 * A0, 2 * A0 + 1):
                    for cc in range(-A0, A0 + 1):
                        if gcd(gcd(a, abs(b)), abs(cc)) != 1:
                            continue
                        disc = b * b - 4 * a * cc
                        if disc >= 0 and isqrt(disc) ** 2 == disc:
                            continue  # reducible
                        if disc < 0:
                            mah = a * max(1.0, abs(cc) / a)  # |root|^2 = c/a
                        else:
                            r1 = (-b + math.sqrt(disc)) / (2 * a)
                            r2 = (-b - math.sqrt(disc)) / (2 * a)
                            mah = a * max(1.0, abs(r1)) * max(1.0, abs(r2))
                        if mah <= Mb * (1 + 1e-12):
                            cnt2 += 2
            bound2 = 2 * (8 * math.exp(2 * H) + 1) ** 3
            tot += 1
            ok += cnt2 <= bound2
            rows.append((H, cnt1, bound1, cnt2, bound2))
        else:
            rows.append((H, cnt1, bound1, None, None))
    batch(ok, tot, "explicit Northcott count N(D,H) dominates the true count (degrees 1 and 2)")
    return rows


def section7(rng):
    P = LOG.P
    P("")
    P("=" * 100)
    P("SECTION 7.  Referee's Lemmas A-D (inputs of the self-contained proof of Theorems V, V') and Step 5 on real data")
    t1, ex = lemma_A_finite(rng)
    P("   Lemma A, finite places: %d exact checks on random (p, d, c, x, y), p in {2,..,13}, d in {2,..,6} (p | d included);" % t1)
    P("     %d points with exactly computed local height: |x| > R => lambda = log|x|; log+|x| <= lambda + g_v;" % ex)
    P("     lambda(0) = g_v; D(0,R) = {lambda <= g_v}; log|x-y| <= g_v + max(lambda(x), lambda(y)); lambda(f x) = d lambda(x)")
    t2, w4, w2 = lemma_A_arch(rng)
    P("   Lemma A, archimedean place: %d checks; max |lambda(0) - g_v| (d-1)/log 2 = %.4f (<= 1);" % (t2, w4))
    P("     max (log|z| - lambda(z)) (d-1)/log(4/3) over |z| >= 2R = %.4f (<= 1)" % w2)
    t3, wd = lemma_D2(rng)
    P("   Lemma D2: %d checks; max distance to f^-2(0) relative to the radius (4^d/d^2) R^(3-2d): %.4f (<= 1)" % (t3, wd))
    t4, eqc = lemma_C_abstract(rng)
    P("   Lemma C on the abstract d-ary tree: %d checks (exhaustive for (d,m) = (2,1),(2,2),(3,1)); equality" % t4)
    P("     Phi = (d-1) m d^m for one point per level-m disk in %d cases (the bound is sharp)" % eqc)
    t5, ns = lemma_C_padic(rng)
    P("   Lemmas B, C, C', C'' on exact p-adic sets: %d checks on %d point sets over Q_3, Q_5, Q_7, Q_13 (d = 2, 3, 4)," % (t5, ns))
    P("     including %d sets with points outside E_m (%d of %d points outside; exact local heights; Markov count"
      % (STATS_C["mixed"], STATS_C["out"], STATS_C["pts"]))
    P("     N - N_in <= d^m N a_v / g_v); max LHS/RHS: %.4f for Lemma C (inside sets), %.4f for Lemma C'"
      % (STATS_C["maxin"], STATS_C["maxratio"]))
    st, t6, mj, mg, wh, sizes = real_data(rng)
    P("   rational preperiodic points of z^2 + c: %d parameters c (3-cycle family and fixed-points-plus-2-cycle family)," % st["params"])
    P("     |T| distribution %s; %d pairs; %d (c, p) with p odd and |c|_p > 1; %d (c, 2) with |c|_2 > 1" % (
        dict(sorted(sizes.items())), st["pairs"], st["tame_places"], st["wild"]))
    P("     %d checks: every t has |t|_p = R; every distance is e^((1-j) g_v) with j a nonnegative integer (max j = %d);" % (t6, mj))
    P("     level-1 disks carry |T|/2 points each; Lemma C for m = 1..5; (A3) at all finite places and at infinity;")
    P("     max over pairs of h(x-y) - h_crit - 3 log 2 = %.4f (<= 0);  (D1) at p = 2: at most 4 classes;" % wh)
    P("     Step 5: %d quadruples with ord_p(A_1) = ord_p(A_2) = -(j_ab + j_ce) k exactly (max gain %s g_v), gain >= 2 g_v," % (st["quads"], mg))
    P("     gain - N_v >= log p; %d points P = (x, m_1 - x, -m_1): h(P) = sum_v eta_v, I(P) minus S_1 inside supp(A_1) u supp(A_2)" % st["points"])
    rows = northcott_count(rng)
    P("   explicit Northcott count of Prop E, n (2^(n+1) e^(nH) + 1)^(n+1):")
    for H, c1, b1, c2, b2 in rows:
        P("     H = %.1f: #rationals %d <= %.0f%s" % (H, c1, b1, ("; #quadratic irrationals %d <= %.0f" % (c2, b2)) if c2 is not None else ""))
