#!/usr/bin/env python3
"""ref1_sec_fields.py -- Sections 1-3 of the referee checks: Lemma 3.7, Lemma 3.8(a), Lemma 3.1.

Every field discriminant is computed exactly (Round 2 maximal order).  Heights are enclosed rigorously by
exact Graeffe root squaring.  h_crit uses floating-point archimedean escape rates (error ~1e-12).
"""
import itertools
import math
from fractions import Fraction as Fr
from math import gcd

import ref1_nf as nf
from ref1_util import LOG

LG2 = math.log(2.0)
_FD_CACHE = {}


def get_fd(G):
    key = tuple(int(x) for x in G)
    if key not in _FD_CACHE:
        _FD_CACHE[key] = nf.FieldData(list(key))
    return _FD_CACHE[key]


def certified_irreducible(G):
    """A rigorous reason for irreducibility over Q, or None (then G is not used)."""
    r = nf.certify_irreducible(G)
    if r is True:
        return "degree patterns"
    if r is False:
        return None
    if nf.eisenstein_prime(G):
        return "Eisenstein"
    if G[0] != 0 and nf.eisenstein_prime(G[::-1]):
        return "Eisenstein (reciprocal)"
    return None


def random_primitive_poly(rng, n, B, lead):
    while True:
        G = [rng.randint(-B, B) for _ in range(n)] + [lead]
        if G[0] == 0:
            continue
        g = 0
        for x in G:
            g = gcd(g, abs(x))
        if g == 1:
            return G


# =============================================================================================== Section 1


def _decide_log_le(lhs_int, n, expo, G, exact_M):
    """Rigorously decide  |lhs_int| <= n^n * M(G)^expo.
    First the exact integer test with M(G) >= exact_M = max(|a_0|, |a_n|); if that is not enough, lower
    bounds for log M(G) from exact Graeffe iteration with increasing depth."""
    if abs(lhs_int) <= n ** n * exact_M ** expo:
        return True
    lhs = math.log(abs(lhs_int))
    for steps in (10, 13, 16):
        lo, _ = nf.mahler_log_bounds(G, steps)
        if lhs <= n * math.log(n) + expo * lo:
            return True
    return False


def check_lemma37(G, label, st, pool, classical=False):
    n = len(G) - 1
    fd = get_fd(G)
    a0 = abs(G[-1])
    Mint = max(a0, abs(G[0]))
    tag = "%s G=%s" % (label, G)
    # (b) the field discriminant divides the order discriminant, with square quotient
    LOG.check(fd.discH % fd.disc == 0 and nf.is_square_int(fd.discH // fd.disc), "index^2 " + tag)
    if n >= 2:
        # (c) Hadamard / Mahler: |Disc G| <= n^n M(G)^(2n-2)
        LOG.check(_decide_log_le(fd.discG, n, 2 * n - 2, G, Mint), "Hadamard " + tag)
        # (c') the order Z[a0*gamma]: |Disc H| <= n^n M(G)^(n(n-1))   (the chain actually proved in Lemma 3.7)
        LOG.check(_decide_log_le(fd.discH, n, n * (n - 1), G, Mint), "order bound " + tag)
    # (d) Lemma 3.7: d_K <= log n + n(n-1) h(gamma)  <=>  |D_K| <= n^n M(G)^(n(n-1))
    ok = _decide_log_le(fd.disc, n, n * (n - 1), G, Mint)
    LOG.check(ok, "LEMMA 3.7 " + tag)
    mlo, mhi = nf.mahler_log_bounds(G, 10)
    rhs = math.log(n) + (n - 1) * mlo  # n(n-1) h = (n-1) log M
    s = st.setdefault(n, dict(count=0, cert=0, minmargin=float("inf"), maxratio=0.0, eq=[], nonmonic=0, wild=0))
    s["count"] += 1
    s["cert"] += fd.certified
    s["nonmonic"] += a0 > 1
    margin = rhs - fd.dK
    if margin < s["minmargin"]:
        s["minmargin"] = margin
        s["argmin"] = (label, G)
    if rhs > 0:
        s["maxratio"] = max(s["maxratio"], fd.dK / (math.log(n) + (n - 1) * mlo))
    if abs(fd.disc) == n ** n * Mint ** (n * (n - 1)) and n >= 2 and G not in s["eq"]:
        s["eq"].append(G)
    if fd.certified:
        pool.append((label, fd))
    return fd


SPECIAL_CLASSICAL = [
    # (label, G, expected field discriminant or None); irreducibility is classical (cyclotomic / biquadratic)
    ("x^2+1", [1, 0, 1], -4),
    ("x^4+1 = Phi_8", [1, 0, 0, 0, 1], 256),
    ("x^8+1 = Phi_16", [1, 0, 0, 0, 0, 0, 0, 0, 1], 2 ** 24),
    ("Phi_5", [1, 1, 1, 1, 1], 125),
    ("Phi_7", [1] * 7, -16807),
    ("Phi_9", [1, 0, 0, 1, 0, 0, 1], -19683),
    ("Phi_11", [1] * 11, -(11 ** 9)),
    ("Phi_12", [1, 0, -1, 0, 1], 144),
    ("Phi_15", [1, -1, 0, 1, -1, 1, 0, -1, 1], 1265625),
    ("Phi_20", [1, 0, -1, 0, 1, 0, -1, 0, 1], 4000000),
    ("Phi_24", [1, 0, 0, 0, -1, 0, 0, 0, 1], 5308416),
]

BIQUAD_PAIRS = [(2, 3), (-1, 2), (-1, 5), (2, 5), (3, 5), (-3, 5), (5, 13), (-1, 3), (6, 10), (-7, 13), (2, -2),
                (17, 5), (-2, -3), (10, 15), (-1, 7), (3, 7), (-3, -7), (21, 5), (2, 7), (-5, 13), (6, 15)]
BIQUAD_KNOWN = {(2, 3): 2304, (-1, 5): 400, (-1, 2): 256, (-1, 3): 144, (5, 13): 4225}


def biquad_poly(A, B):
    """Minimal polynomial of sqrt(A) + sqrt(B): x^4 - 2(A+B) x^2 + (A-B)^2 (irreducible iff A, B, AB are
    non-squares in Q)."""
    assert not nf.is_square_frac(Fr(A)) and not nf.is_square_frac(Fr(B)) and not nf.is_square_frac(Fr(A * B))
    return [(A - B) ** 2, 0, -2 * (A + B), 0, 1]


def section1(rng, pool):
    LOG.P("")
    LOG.P("=" * 100)
    LOG.P("SECTION 1.  Lemma 3.7:  K = Q(gamma), n = [K:Q]  ==>  d_K <= log n + n(n-1) h(gamma)")
    LOG.P("   exact: Disc(H) = a0^((n-1)(n-2)) Disc(G); field discriminant by Round 2; rigorous Mahler bounds")
    st = {}
    used = skipped = 0
    leads = [1, 1, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12]
    for n in (1, 2, 3, 4):
        for lead in leads:
            for B in (2, 6, 30, 200):
                for _ in range(5):
                    G = random_primitive_poly(rng, n, B, lead)
                    if certified_irreducible(G) is None:
                        skipped += 1
                        continue
                    check_lemma37(G, "random", st, pool)
                    used += 1
    for n in (5, 6):
        for lead in (1, 1, 2, 3):
            for B in (2, 6):
                for _ in range(5):
                    G = random_primitive_poly(rng, n, B, lead)
                    if certified_irreducible(G) is None:
                        skipped += 1
                        continue
                    check_lemma37(G, "random", st, pool)
                    used += 1
    LOG.P("   random primitive polynomials: %d used (irreducibility certified), %d discarded (not certified)"
          % (used, skipped))
    # structured adversarial families
    fam = 0
    for n in range(2, 7):
        for mm in (2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 30, 210):
            G = [-mm] + [0] * (n - 1) + [1]
            assert certified_irreducible(G)
            check_lemma37(G, "x^n-m", st, pool)
            fam += 1
    rejected_reducible = 0
    for n in range(2, 6):
        for a, b in ((2, 3), (3, 2), (4, 3), (5, 2), (9, 2), (2, 5), (7, 3), (12, 5), (2, 1), (3, 1), (5, 1), (6, 1),
                     (4, 1), (9, 4)):
            G = [-b] + [0] * (n - 1) + [a]
            if certified_irreducible(G) is None:
                rejected_reducible += 1
                continue
            check_lemma37(G, "a x^n-b", st, pool)
            fam += 1
    for label, G, D in SPECIAL_CLASSICAL:
        fd = check_lemma37(G, label, st, pool, classical=True)
        if D is not None:
            LOG.check(fd.disc == D, "classical discriminant of %s: got %d, expected %d" % (label, fd.disc, D))
        fam += 1
    for A, B in BIQUAD_PAIRS:
        fd = check_lemma37(biquad_poly(A, B), "sqrt(%d)+sqrt(%d)" % (A, B), st, pool, classical=True)
        if (A, B) in BIQUAD_KNOWN:
            LOG.check(fd.disc == BIQUAD_KNOWN[(A, B)], "biquadratic discriminant (%d,%d)" % (A, B))
        fam += 1
    small_height = [[-1, -1, 0, 1], [-1, 0, 0, -1, 1], [-1, -1, 0, 0, 1], [-1, -1, 0, 0, 0, 1],
                    [-1, -1, 0, 0, 0, 0, 1], [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1], [-1, 1, 0, 1], [1, -1, -1, 1, 1]]
    for G in small_height:
        if certified_irreducible(G) is None:
            continue
        check_lemma37(G, "small height", st, pool)
        fam += 1
    big = 0
    for n in (2, 3):
        for lead in (1, 7, 1000003):
            for _ in range(8):
                G = random_primitive_poly(rng, n, 10 ** 6, lead)
                if certified_irreducible(G) is None:
                    continue
                check_lemma37(G, "large coefficients", st, pool)
                big += 1
    LOG.P("   structured families: %d fields (x^n-m, a x^n-b, cyclotomic, biquadratic, small Mahler measure);"
          % fam)
    LOG.P("   %d reducible binomials correctly refused by the certifier; %d fields with coefficients ~1e6"
          % (rejected_reducible, big))
    LOG.P("   %-3s %-6s %-9s %-9s %-13s %-13s %s" % ("n", "fields", "non-monic", "disc cert", "min margin",
                                                    "max LHS/RHS", "worst case"))
    for n in sorted(st):
        s = st[n]
        LOG.P("   %-3d %-6d %-9d %-9d %-13.6f %-13.6f %s" % (n, s["count"], s["nonmonic"], s["cert"],
                                                           s["minmargin"], s["maxratio"], s.get("argmin")))
    eqs = [(n, G) for n in sorted(st) for G in st[n]["eq"]]
    LOG.P("   exact equality |D_K| = n^n M^(n(n-1)) attained for: %s" % (eqs if eqs else "none"))
    LOG.P("   (margin = log n + n(n-1) h_lower - d_K >= 0 required, h_lower a rigorous lower bound; LHS/RHS uses the")
    LOG.P("    same lower bound, so it is an upper estimate of the true ratio; 'disc cert' = discriminant fully factored, so")
    LOG.P("    the Round 2 order is provably maximal; otherwise d_K is replaced by an upper bound, still rigorous)")
    return st


# =============================================================================================== Section 2


def subalgebra_dim(K, gens):
    """dim_Q of the Q-subalgebra of K generated by gens (= degree of the subfield Q(gens))."""
    basis = []

    def add(v):
        v = list(v)
        for pc, bv in basis:
            if v[pc] != 0:
                f = v[pc] / bv[pc]
                v = [x - f * y for x, y in zip(v, bv)]
        piv = next((i for i, x in enumerate(v) if x != 0), None)
        if piv is None:
            return False
        basis.append((piv, v))
        return True

    queue = [K.one()]
    add(K.one())
    while queue:
        x = queue.pop()
        for g in gens:
            y = K.mul(x, g)
            if add(y):
                queue.append(y)
    return len(basis)


def orbit_finite(K, t, c, d, maxlen=12):
    seen = [list(t)]
    z = list(t)
    for _ in range(maxlen):
        z = K.add(K.power(z, d), c)
        if z in seen:
            return True
        seen.append(z)
    return False


PAIR_STATS = {"n": 0, "max": -float("inf")}


def lemma38_case(label, fam, fd, c_el, T, d, st, rng):
    """One instance of Lemma 3.8(a): c = c_el in K, T = list of preperiodic points of z^d + c in K."""
    K = fd.K
    n = K.n
    tag = "[%s] %s d=%d" % (fam, label, d)
    for t in T:
        if not LOG.check(orbit_finite(K, t, c_el, d), "preperiodicity " + tag):
            return None
    if subalgebra_dim(K, [c_el] + T) != n:
        return "subfield"
    D = n
    mc = K.minpoly_int(c_el)
    hcrit, (hc_lo, hc_hi), n_c, a0c, sig = nf.hcrit_unicritical(K, c_el, d, mc)
    # (i) |h_crit - h(c)/d| <= log 2/(d-1)
    dev = max(abs(hcrit - hc_lo / d), abs(hcrit - hc_hi / d))
    LOG.check(dev <= LG2 / (d - 1) + 1e-9, "|h_crit - h(c)/d| " + tag)
    # (ii) h(t) <= h(c)/d + log 2, with the local statements behind it
    roots = K.roots()
    worst_t = -float("inf")
    for t in T:
        mt = K.minpoly_int(t)
        n_t, a0t = len(mt) - 1, abs(mt[-1])
        ht_lo, ht_hi = nf.height_bounds(mt, 8)
        LOG.check(ht_hi <= hc_lo / d + LG2 + 1e-9, "h(t) <= h(c)/d + log 2 " + tag)
        worst_t = max(worst_t, ht_hi - hc_lo / d - LG2)
        # finite places: sum r_v log^+|t|_v = log a0(t)/n_t <= (1/d) log a0(c)/n_c   (exact integers)
        LOG.check(a0t ** (d * n_c) <= a0c ** n_t, "finite part of h(t) " + tag)
        # infinite places: |sigma(t)| <= 2 max(1,|sigma(c)|)^(1/d)
        for rt, s in zip(roots, sig):
            LOG.check(abs(K.embed(t, rt)) <= 2.0 * max(1.0, abs(s)) ** (1.0 / d) * (1 + 1e-9),
                      "archimedean bound on t " + tag)
    # (ii') differences of preperiodic points: h(a - b) <= h_crit + 3 log 2.  This is the unicritical form of
    #       Looper's (86)-(87), the input of Lemma 3.8(b) and of the referee's Prop G (Lemma A, (A3)).
    pairs = [(a, b) for i, a in enumerate(T) for b in T[i + 1:] if list(a) != list(b)]
    if len(pairs) > 6:
        pairs = rng.sample(pairs, 6)
    for a, b in pairs:
        md = K.minpoly_int(K.sub(a, b))
        hd_lo, hd_hi = nf.height_bounds(md, 8)
        LOG.check(hd_hi <= hcrit + 3 * LG2 + 1e-9, "h(a - b) <= h_crit + 3 log 2 " + tag)
        PAIR_STATS["n"] += 1
        PAIR_STATS["max"] = max(PAIR_STATS["max"], hd_hi - hcrit - 3 * LG2)
    # (iii) generators: each new generator at least doubles the degree, so r <= log2 D
    gens, dims, chosen = [c_el], [subalgebra_dim(K, [c_el])], []
    while dims[-1] < n:
        for t in T:
            dd = subalgebra_dim(K, gens + [t])
            if dd > dims[-1]:
                gens.append(t)
                chosen.append(t)
                dims.append(dd)
                break
        else:
            raise AssertionError("generators exhausted " + tag)
    r = len(chosen)
    LOG.check(dims[0] == n_c and all(dims[i + 1] % dims[i] == 0 and dims[i + 1] >= 2 * dims[i]
                                     for i in range(r)) and 2 ** r <= D, "degree doubling " + tag)
    # primitive element in the grid {1..D^2}^r
    D2 = D * D
    prim, nonprim = [], 0
    for nu in itertools.product(range(1, D2 + 1), repeat=r):
        gam = list(c_el)
        for nj, tj in zip(nu, chosen):
            gam = K.add(gam, K.scale(nj, tj))
        mp = K.minpoly_int(gam)
        if len(mp) - 1 == n:
            prim.append((nu, mp))
        else:
            nonprim += 1
    bound_np = 0 if r == 0 else (D * (D - 1) // 2) * D2 ** (r - 1)
    LOG.check(len(prim) >= 1 and nonprim <= bound_np, "primitive element grid (non-primitive %d > %d) %s"
              % (nonprim, bound_np, tag))
    sample = [prim[0], prim[-1]] + [prim[rng.randrange(len(prim))] for _ in range(min(3, len(prim)))]
    for nu, mp in sample:
        hg_lo, hg_hi = nf.height_bounds(mp, 8)
        if r >= 1:  # for r = 0 the element is gamma = c itself and the bound is the identity h(gamma) = h(c)
            rhs = hc_lo * (1.0 + r / d) + r * (LG2 + 2 * math.log(D)) + math.log(r + 1)
            LOG.check(hg_hi <= rhs + 1e-9, "h(gamma) bound " + tag)
        LOG.check(fd.dK <= math.log(D) + D * (D - 1) * hg_lo + 1e-9, "Lemma 3.7 at gamma " + tag)
    # (iv) the statement
    rmax = int(math.floor(math.log2(D) + 1e-12))
    Lam = D * (D - 1) * (d + math.log2(D))
    C3 = math.log(D) + D * (D - 1) * ((d + rmax) * LG2 + rmax * (LG2 + 2 * math.log(D)) + math.log(rmax + 1))
    LOG.check(fd.dK <= Lam * hcrit + C3 + 1e-9, "LEMMA 3.8(a) " + tag)
    key = (fam, D)
    s = st.setdefault(key, dict(count=0, maxexc=-float("inf"), maxslope=0.0, maxdev=0.0, maxt=-float("inf"),
                                maxdK=0.0, rmaxseen=0, hmin=float("inf"), hmax=0.0, ram=0))
    s["count"] += 1
    s["maxexc"] = max(s["maxexc"], fd.dK - Lam * hcrit - C3)
    if hcrit > 1.0:
        s["maxslope"] = max(s["maxslope"], fd.dK / hcrit)
    s["maxdev"] = max(s["maxdev"], dev * (d - 1) / LG2)
    s["maxt"] = max(s["maxt"], worst_t)
    s["maxdK"] = max(s["maxdK"], fd.dK)
    s["rmaxseen"] = max(s["rmaxseen"], r)
    s["hmin"], s["hmax"] = min(s["hmin"], hcrit), max(s["hmax"], hcrit)
    s["ram"] += abs(fd.disc) > 1
    return (fd.dK, hcrit, Lam, C3)


def _sqf_decomp(x):
    """x nonzero rational: x = A * s^2 with A a squarefree integer (sign included), s a positive rational."""
    N = x.numerator * x.denominator
    A, t = nf.squarefree_part(N)
    return A, Fr(t, x.denominator)


def family_F1(rng, st):
    """alpha a root of a certified irreducible G (any degree 1..4, monic or not), c = alpha - alpha^d, so
    alpha is a fixed point of z^d + c; T = {alpha} (and -alpha for even d)."""
    cnt = 0
    for n in (1, 2, 3, 4):
        for lead in (1, 1, 2, 3, 5, 12):
            for B in (2, 5, 20, 300, 5000):
                for _ in range(3):
                    G = random_primitive_poly(rng, n, B, lead)
                    if certified_irreducible(G) is None:
                        continue
                    fd = get_fd(G)
                    K = fd.K
                    al = fd.alpha()
                    for d in (2, 3) + ((4, 5) if rng.random() < 0.35 else ()):
                        c = K.sub(al, K.power(al, d))
                        T = [al] + ([K.scale(-1, al)] if d % 2 == 0 else [])
                        if lemma38_case("G=%s" % G, "F1 fixed pt, generic", fd, c, T, d, st, rng) not in (None, "subfield"):
                            cnt += 1
    return cnt


def family_F1b(rng, st):
    """Fields ramified exactly where c has poles: alpha = k/sqrt(q), p^(-j/e), ...  (non-monic generators)."""
    polys = [[-1, 0, q] for q in (2, 3, 5, 7, 13)] + [[-4, 0, 3], [-4, 0, 5], [-9, 0, 7]]
    polys += [[-1, 0, 0, p] for p in (2, 3, 5, 7)] + [[-1, 0, 0, p * p] for p in (2, 3, 5)]
    polys += [[-1, 0, 0, 0, p] for p in (2, 3, 5)] + [[-2, 0, 0, 0, 3], [-3, 0, 0, 0, 2], [-5, 0, 0, 12]]
    cnt = 0
    for G in polys:
        if certified_irreducible(G) is None:
            continue
        fd = get_fd(G)
        K = fd.K
        al = fd.alpha()
        for d in (2, 3, 4):
            c = K.sub(al, K.power(al, d))
            T = [al] + ([K.scale(-1, al)] if d % 2 == 0 else [])
            if lemma38_case("G=%s" % G, "F1b fixed pt, ramified at poles", fd, c, T, d, st, rng) not in (None, "subfield"):
                cnt += 1
    return cnt


def family_F2(rng, st):
    """d = 2, c rational: T = fixed points and points of period 2 (and their negatives);
    K_0 = Q(sqrt(1-4c), sqrt(-3-4c)) is Q, quadratic or biquadratic."""
    cs = [Fr(a, b) for b in range(1, 10) for a in range(-12, 13) if gcd(a, b) == 1]
    cs += [Fr(-1, q) for q in (3, 5, 7, 11, 13, 17, 29, 37, 101, 1009)]
    cs += [Fr(-q) for q in (3, 5, 7, 11, 101)] + [Fr(1009), Fr(-1013, 7), Fr(7, 1009), Fr(-2003, 30)]
    cnt = 0
    for c in cs:
        u, w = 1 - 4 * c, -3 - 4 * c
        if u == 0 or w == 0:
            continue
        A, sA = _sqf_decomp(u)
        B, sB = _sqf_decomp(w)
        if A == 1 and B == 1:
            fd = get_fd([-1, 1])
            K = fd.K
            rA, rB = K.one(), K.one()
        elif A == 1 or B == 1 or A == B:
            m = B if A == 1 else A
            fd = get_fd([-m, 0, 1])
            K = fd.K
            rA = K.one() if A == 1 else K.gen()
            rB = K.one() if B == 1 else K.gen()
        else:
            fd = get_fd(biquad_poly(A, B))
            K = fd.K
            th = K.gen()
            th3 = K.power(th, 3)
            rA = K.scale(Fr(1, 2 * (B - A)), K.sub(th3, K.scale(3 * A + B, th)))
            rB = K.sub(th, rA)
        assert K.mul(rA, rA) == K.const(A) and K.mul(rB, rB) == K.const(B)
        ce = K.const(c)
        half = Fr(1, 2)
        fix = [K.add(K.const(half), K.scale(sg * sA * half, rA)) for sg in (1, -1)]
        per = [K.add(K.const(-half), K.scale(sg * sB * half, rB)) for sg in (1, -1)]
        f = lambda z: K.add(K.mul(z, z), ce)
        assert all(f(z) == z for z in fix) and f(per[0]) == per[1] and f(per[1]) == per[0]
        T = fix + per + [K.scale(-1, z) for z in fix + per]
        if lemma38_case("c=%s" % c, "F2 d=2, c in Q, periods 1,2", fd, ce, T, 2, st, rng) not in (None, "subfield"):
            cnt += 1
    return cnt


def family_F3(rng, st):
    """d = 2, c = -(s^2+s+2), s rational: the cubic z^3 - s z^2 + e2 z - e3 has a 3-cycle as its roots
    (cyclic cubic field, ramified); verified exactly in the field."""
    cnt = 0
    for b in range(1, 8):
        for a in range(-12, 13):
            if gcd(a, b) != 1:
                continue
            s = Fr(a, b)
            c = -(s * s + s + 2)
            e2 = -(s * s + 2 * s + 3)
            e3 = (e2 - s ** 3 + 3 * s * e2 - c * s) / 3
            G = nf.primitive_int([-e3, e2, -s, 1])
            if certified_irreducible(G) is None:
                continue
            fd = get_fd(G)
            K = fd.K
            al = fd.alpha()
            ce = K.const(c)
            f = lambda z: K.add(K.mul(z, z), ce)
            z1, z2 = f(al), f(f(al))
            assert f(z2) == al and z1 != al, "3-cycle identity fails for s=%s" % s
            T = [al, z1, z2] + [K.scale(-1, z) for z in (al, z1, z2)]
            if lemma38_case("s=%s c=%s" % (s, c), "F3 d=2, cubic 3-cycles", fd, ce, T, 2, st, rng) not in (None, "subfield"):
                cnt += 1
    return cnt


def family_F4(rng, st):
    """d = 2, c rational: beta with f(beta) = -alpha, alpha a fixed point (so f^2(beta) = alpha); beta is a
    root of x^4 + (2c+1) x^2 + (c^2+2c), a quartic that is usually non-Galois (group D_4).
    (The first preimages of alpha are only +-alpha: x^4 + (2c-1)x^2 + c^2 = (x^2-x+c)(x^2+x+c).)"""
    cnt = 0
    cs = [Fr(a, b) for b in range(1, 8) for a in range(-10, 11) if gcd(a, b) == 1 and a != 0]
    cs += [Fr(-1, q) for q in (11, 13, 101)] + [Fr(-101), Fr(1009, 7), Fr(-7, 1009)]
    for c in cs:
        assert nf.pmul([c, -1, 1], [c, 1, 1]) == [c * c, 0, 2 * c - 1, 0, 1]
        G = nf.primitive_int([c * c + 2 * c, 0, 2 * c + 1, 0, 1])
        if certified_irreducible(G) is None:
            continue
        fd = get_fd(G)
        K = fd.K
        be = fd.alpha()
        ce = K.const(c)
        f = lambda z: K.add(K.mul(z, z), ce)
        al = K.scale(-1, f(be))
        assert f(al) == al and f(f(be)) == al and f(be) != al
        al2 = K.sub(K.one(), al)
        assert f(al2) == al2
        T = [be, K.scale(-1, be), al, al2, K.scale(-1, al), K.scale(-1, al2)]
        if lemma38_case("c=%s" % c, "F4 d=2, 2nd preimages of fixed pts", fd, ce, T, 2, st, rng) not in (None, "subfield"):
            cnt += 1
    return cnt


def family_F6(rng, st):
    """Post-critically finite parameters (h_crit = 0): tests the additive constant C_3 alone."""
    cases = [
        ("c=i, d=2", [1, 0, 1], 2),
        ("c^3+2c^2+c+1=0 (0 of period 3), d=2", [1, 1, 2, 1], 2),
        ("c^3+2c^2+2c+2=0 (Misiurewicz), d=2", [2, 2, 2, 1], 2),
        ("c=i, d=3 (0 of period 2)", [1, 0, 1], 3),
        ("c^2-c+1=0, d=4 (0 of period 2)", [1, -1, 1], 4),
        ("c=-2, d=2", [2, 1], 2),
        ("c=-1, d=2", [1, 1], 2),
        ("c=0, d=5", [0, 1], 5),
    ]
    cnt = 0
    for label, G, d in cases:
        fd = get_fd(G)
        K = fd.K
        ce = fd.alpha()
        orb, z = [], K.zero()
        for _ in range(8):
            if z in orb:
                break
            orb.append(z)
            z = K.add(K.power(z, d), ce)
        T = orb + [K.scale(-1, t) for t in orb if d % 2 == 0]
        res = lemma38_case(label, "F6 post-critically finite", fd, ce, T, d, st, rng)
        if res not in (None, "subfield"):
            LOG.check(res[1] < 1e-9, "h_crit = 0 for PCF " + label)
            cnt += 1
    return cnt


def section2(rng):
    LOG.P("")
    LOG.P("=" * 100)
    LOG.P("SECTION 2.  Lemma 3.8(a):  K_0 = Q(c,T), [K_0:Q] <= D  ==>  d_{K_0} <= Lambda h_crit + C_3,")
    LOG.P("   Lambda = D(D-1)(d + log2 D),  C_3 = log D + D(D-1)[(d+r)log2 + r(log2 + 2 log D) + log(r+1)], r = floor(log2 D)")
    st = {}
    counts = [("F1", family_F1(rng, st)), ("F1b", family_F1b(rng, st)), ("F2", family_F2(rng, st)),
              ("F3", family_F3(rng, st)), ("F4", family_F4(rng, st)), ("F6", family_F6(rng, st))]
    LOG.P("   instances: " + ", ".join("%s=%d" % x for x in counts))
    LOG.P("   per instance: T preperiodic (exact orbit in K_0); Q(c,T) = K_0; |h_crit - h(c)/d| <= log2/(d-1);")
    LOG.P("   h(t) <= h(c)/d + log 2 (global, finite part exact, each archimedean embedding); degree doubling;")
    LOG.P("   primitive element c + sum n_j t_j in {1..D^2}^r with the proof's count of failures; h(gamma) bound;")
    LOG.P("   Lemma 3.7 at gamma; final inequality.")
    LOG.P("   %-34s %-2s %-5s %-6s %-11s %-9s %-9s %-10s %-8s %-9s" % (
        "family", "D", "cases", "ramif.", "max LHS-RHS", "max d_K", "max hcrit", "sup dK/h", "max dev", "max h(t)-"))
    tot = 0
    for key in sorted(st):
        s = st[key]
        tot += s["count"]
        LOG.P("   %-34s %-2d %-5d %-6d %-11.4f %-9.4f %-9.3f %-10.4f %-8.4f %-9.4f" % (
            key[0], key[1], s["count"], s["ram"], s["maxexc"], s["maxdK"], s["hmax"], s["maxslope"], s["maxdev"], s["maxt"]))
    LOG.P("   total instances: %d" % tot)
    LOG.P("   differences of preperiodic points in K_0: %d pairs, max of h(a-b) - h_crit - 3 log 2 = %.4f (<= 0)"
          % (PAIR_STATS["n"], PAIR_STATS["max"]))
    LOG.P("   (max LHS-RHS = max of d_K0 - Lambda h_crit - C_3, must be <= 0; sup dK/h over cases with h_crit > 1;")
    LOG.P("    max dev = max |h_crit - h(c)/d| (d-1)/log 2, must be <= 1; last column = max h(t) - h(c)/d - log 2 <= 0)")
    return st


# =============================================================================================== Section 3


def section3(rng, pool):
    LOG.P("")
    LOG.P("=" * 100)
    LOG.P("SECTION 3.  Lemma 3.1 (monotonicity of rad + d under field extension), local form at each prime:")
    LOG.P("   delta_p := dim_Fp rad(O_K/pO_K) = sum_{P|p} (e_P - 1) f_P  <=  v_p(D_K)   [different exponent >= e-1]")
    seen = set()
    nfields = nprimes = wild = tame_eq = 0
    worst = []
    for label, fd in pool:
        key = tuple(fd.H)
        if key in seen or not fd.certified:
            continue
        seen.add(key)
        if len(seen) > 700:
            break
        nfields += 1
        rams, fac, complete = fd.ramified_primes()
        assert complete
        for p in rams:
            dlt = nf.radical_dim(fd.K, fd.W, p)
            v = fac[p]
            nprimes += 1
            LOG.check(1 <= dlt <= v, "delta_p <= v_p(D_K): %s p=%d delta=%d v=%d" % (label, p, dlt, v))
            LOG.check(dlt <= fd.n - 1, "delta_p <= n-1: %s p=%d" % (label, p))
            if p > fd.n:
                LOG.check(dlt == v, "tame equality delta_p = v_p(D_K): %s p=%d" % (label, p))
                tame_eq += 1
            if dlt < v:
                wild += 1
                if len(worst) < 6:
                    worst.append((label, fd.G, p, dlt, v))
        # an unramified prime has reduced O_K/pO_K
        for p in (2, 3, 5, 7, 11, 13):
            if fd.disc % p != 0:
                LOG.check(nf.radical_dim(fd.K, fd.W, p) == 0, "unramified prime has delta_p = 0")
                break
    LOG.P("   fields: %d (all with certified maximal order); ramified (field, prime) pairs: %d" % (nfields, nprimes))
    LOG.P("   tame primes p > n with equality delta_p = v_p(D_K): %d;  wild pairs with delta_p < v_p(D_K): %d"
          % (tame_eq, wild))
    for w in worst[:4]:
        LOG.P("     wild example: %s G=%s p=%d: delta_p=%d < v_p(D_K)=%d" % w)
    # relative version F = Q(sqrt A) inside K = Q(sqrt A, sqrt B), points P in H(Q):
    #   [rad_F - rad_K]_p = (delta^K/4 - delta^F/2) log p  <=  [d_K - d_F]_p = (v_p(D_K)/4 - v_p(D_F)/2) log p
    rel = 0
    for A, B in BIQUAD_PAIRS:
        fK = get_fd(biquad_poly(A, B))
        AB, _ = nf.squarefree_part(A * B)
        for m in (A, B, AB):
            fF = get_fd([-m, 0, 1])
            for p in fK.ramified_primes()[0]:
                dK_, dF_ = nf.radical_dim(fK.K, fK.W, p), nf.radical_dim(fF.K, fF.W, p)
                vK, vF = nf.vp(fK.disc, p), (nf.vp(fF.disc, p) if fF.disc % p == 0 else 0)
                LOG.check(Fr(dK_, 4) - Fr(dF_, 2) <= Fr(vK, 4) - Fr(vF, 2),
                          "relative monotonicity Q(sqrt %d) < Q(sqrt %d, sqrt %d) at p=%d" % (m, A, B, p))
                LOG.check(Fr(2 - dF_, 2) <= 2 * Fr(4 - dK_, 4), "rad_F <= [K:F] rad_K at p=%d" % p)
                rel += 1
    LOG.P("   relative form for quadratic subfields F of biquadratic K, P in H(Q): %d (F, K, p) triples" % rel)
    # end-to-end: explicit points over explicit fields
    e2e = 0
    worst_gap = float("inf")
    for G in ([-6, 0, 1], [-6, 0, 0, 1], [-6, 0, 0, 0, 1], [-10, 0, 0, 1], [1, 0, -10, 0, 1], [-2, 0, 0, 0, 1],
              [-15, 0, 1], [-30, 0, 0, 1]):
        fd = get_fd(G)
        n = fd.n
        for a in range(1, 9):
            for b in range(1, 6):
                coords = (2 ** a * 5 ** (a % 2), 3 ** b, -(2 ** a * 5 ** (a % 2) + 3 ** b))
                supp, _ = nf.factorize(abs(coords[0] * coords[1] * coords[2]))
                radQ = sum(math.log(p) for p in supp)
                radK = 0.0
                for p in supp:
                    dlt = nf.radical_dim(fd.K, fd.W, p) if fd.disc % p == 0 else 0
                    radK += (n - dlt) / n * math.log(p)
                LOG.check(radQ - radK <= fd.dK + 1e-9, "rad_Q - rad_K <= d_K, G=%s P=%s" % (G, coords))
                LOG.check(radQ <= n * radK + 1e-9, "rad_Q <= n rad_K, G=%s P=%s" % (G, coords))
                worst_gap = min(worst_gap, fd.dK - (radQ - radK))
                e2e += 1
    LOG.P("   end-to-end: %d (field, point) pairs, P = (x, y, -x-y) in H(Q); min of d_K - (rad_Q - rad_K) = %.2e"
          % (e2e, abs(worst_gap)))
    LOG.P("   (the minimum 0 is attained: Q(cbrt 10) has D_K = -300, all ramification tame, so Lemma 3.1 is sharp)")
