#!/usr/bin/env python3
"""ref1_sec_trees.py -- Section 4 of the referee checks: Lemma 3.9 on explicit K_v-rational trees.

Setting.  K_v is the completion of a number field at its unique place above p (class LocalNF: uniformiser pi,
residue field F_q, e = e(K_v/Q_p)); f = z^d + c with ord(c) = -k d < 0; R = |c|_v^(1/d); E = D(0,R);
E_m = f^-m(E); g_v = (1/d) log|c|_v = k log|pi^-1|_v.  Every K_v-point of E_1 has ord = -k, hence is
z = sum_{i>=0} a_i pi^(i-k) with digits a_i and a_0 != 0, and ord(z - z') = (first index where the digits
differ) - k.  Put L_j := k j (d-1); the tame radius r_j = R^(1-j(d-1)) corresponds to "digits agree below L_j".

Why a finite census is rigorous in EVERY residue characteristic.  Let z in E_j and |w - z|_v <= r_j.  The
iterates f^i(z), i < j, lie in E_1, so they have absolute value R.  If |w' - z'| <= s <= R and |z'| = R then
|f(w') - f(z')| = prod_{zeta^d=1} |w' - zeta z'| <= s R^(d-1).  Inductively |f^i(w) - f^i(z)| <= r_j R^(i(d-1))
<= R^(2-d) <= R for i < j and |f^j(w) - f^j(z)| <= R, so w in E_j; the argument is symmetric in z and w.
Hence membership of a digit-prefix class of length >= L_m in E_m is decided by any one of its points, and
census_bruteforce (which tests the zero-padded representative of every prefix) is exhaustive.

Predictions tested in the tame case p does not divide d (g := gcd(d, q-1), u := -c pi^(kd) a unit):
  P1  the census is a union of full prefix classes of length L_m;
  P2  the number of K_v-rational level-j disks is g^j if u is a d-th power residue and 0 otherwise
      (Krasner: a level-1 disk has a K_v-point iff its centre, a d-th root of -c, lies in K_v);
  P3  two points of E_m(K_v) in a common level-j disk but distinct level-(j+1) disks differ first at digit
      L_j exactly, i.e. log|z - z'|_v = (1 - j(d-1)) g_v                          [Lemma 3.9(a); Looper 2019, 3.3]
  P4  each level-m disk has g^(m-j) - g^(m-j-1) rational level-m disks at that distance   [Looper's census]
  P5  for a, b in a common level-m disk inside B_{1,j} and p, q in B_{1,l}, l != j, both cross-ratios have
      log|.|_v = (i_ab + i_pq) log|pi^-1| >= (m+1)(d-1) g_v with equality attained; the Pluecker identity
      (a-p)(q-b) + (a-q)(b-p) = (p-q)(b-a) holds exactly; |a - p|_v = e^(g_v), so N_v/(r_v g_v) = 1/k <= 1.
Wild places p | d: the same censuses show that the tame structure fails, and test the clustering bound (D1)
of the referee's Lemma D:  E_j is contained in at most d^j disks of radius R^(1-j(d-1)) |d|_v^(-j), j = 1, 2.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, log

import ref1_local as loc
from ref1_local import LocalNF, first_diff
from ref1_util import LOG


def batch(ok, total, msg):
    """One logical assertion made of `total` elementary ones."""
    if total == 0:
        return
    LOG.nchecks += total - 1
    LOG.check(ok == total, "%s (%d/%d)" % (msg, ok, total))


def fmt_elt(x):
    if all(t == 0 for t in x[1:]):
        return str(x[0])
    return "(" + ",".join(str(t) for t in x) + ")"


def unit_power_residue(F, u, d):
    """Is the residue class of the unit u a d-th power in the residue field F_q?"""
    g = gcd(d, F.q - 1)
    w = F.sub(F.pow(u, (F.q - 1) // g), F.one())
    return F.is_zero(w) or F.ord(w) >= 1


def c_from_unit(F, u, kd):
    """c = -u pi^(-kd)."""
    return F.neg(F.mul(u, F.unif_pow(-kd)))


def spectrum_of(reps):
    sp = Counter()
    for a, b in combinations(reps, 2):
        sp[first_diff(a, b)] += 1
    return sp


def tame_case(F, d, c, m, extra, rng, method, rows, nsample=250):
    p, q = F.p, F.q
    assert d % p != 0
    oc = F.ord(c)
    assert oc < 0 and oc % d == 0
    k = -oc // d
    g = gcd(d, q - 1)
    label = "%s d=%d c=%s m=%d" % (F.name().split(" (")[0], d, fmt_elt(c), m)
    u = F.neg(F.mul(c, F.unif_pow(k * d)))
    LOG.check(F.ord(u) == 0, label + ": -c pi^(kd) is a unit")
    is_pow = unit_power_residue(F, u, d)
    Lj = [k * j * (d - 1) for j in range(m + 1)]
    Ltot = Lj[m] + extra
    if method == "brute":
        pts = loc.census_bruteforce(F, d, c, m, k, Ltot)
    else:
        pts, ok, tot = loc.census_pruned(F, d, c, m, k, extra, rng)
        batch(ok, tot, label + ": membership in E_j depends only on the first L_j digits (random completions)")
    npred = (g ** m) * (q ** extra) if is_pow else 0
    LOG.check(len(pts) == npred, "%s: P1 |census| = %d, predicted g^m q^extra = %d" % (label, len(pts), npred))
    disks = []
    for j in range(1, m + 1):
        cnt = Counter(t[:Lj[j]] for t in pts)
        disks.append(len(cnt))
        LOG.check(len(cnt) == (g ** j if is_pow else 0), "%s: P2 level-%d rational disks = %d" % (label, j, len(cnt)))
        LOG.check(all(v == g ** (m - j) * q ** extra for v in cnt.values()), "%s: P1 level-%d classes are full" % (label, j))
        if method == "brute" and j < m and (q - 1) * q ** (Lj[j] - 1) <= 30000:
            LOG.check(set(loc.census_bruteforce(F, d, c, j, k, Lj[j])) == set(cnt),
                      "%s: independent level-%d census agrees with the prefixes of the level-%d census" % (label, j, m))
    row = dict(field=F.name().split(" (")[0], d=d, c=fmt_elt(c), k=k, g=g, m=m, method=method, disks=disks,
               pow=is_pow, gain=None, quads=0, e=F.e, q=q)
    if not pts:
        rows.append(row)
        return row
    # P3 / P4 on one representative per level-m disk
    reps = sorted(set(t[:Lj[m]] for t in pts))
    allowed = set(Lj[:m])
    ok = tot = 0
    for a in reps:
        cnt = Counter(first_diff(a, b) for b in reps if b != a)
        tot += 1
        ok += set(cnt) <= allowed and all(cnt.get(Lj[j], 0) == g ** (m - j) - g ** (m - j - 1) for j in range(m))
    batch(ok, tot, label + ": P3/P4 split indices are exactly L_j with Looper's census g^(m-j) - g^(m-j-1)")
    # exact validation of ord(z - z') = first_diff - k in the field
    table = loc.digit_table(F, k, Ltot)
    cache = {}

    def elt(t):
        if t not in cache:
            cache[t] = loc.grid_point(F, t, k, table)
        return cache[t]

    ok = tot = 0
    for _ in range(min(200, len(pts) * (len(pts) - 1))):
        a, b = rng.choice(pts), rng.choice(pts)
        if a == b:
            continue
        tot += 1
        ok += F.ord(F.sub(elt(a), elt(b))) == first_diff(a, b) - k
    batch(ok, tot, label + ": ord(z - z') = first differing digit - k (exact field arithmetic)")
    # P5 gains
    if g >= 2 and extra >= 1:
        cls = defaultdict(list)
        for t in pts:
            cls[t[:Lj[1]]].append(t)
        keys = sorted(cls)
        grp = {}
        for key in keys:
            gd = defaultdict(list)
            for t in cls[key]:
                gd[t[:Lj[m]]].append(t)
            grp[key] = list(gd.values())
        target = (m + 1) * (d - 1) * k
        ok = tot = 0
        for _ in range(nsample):
            kj, kl = rng.sample(keys, 2)
            a, b = rng.sample(rng.choice(grp[kj]), 2)
            pp, qq = rng.sample(cls[kl], 2)
            iab, ipq = first_diff(a, b), first_diff(pp, qq)
            A, B, P, Q = elt(a), elt(b), elt(pp), elt(qq)
            n1 = F.mul(F.sub(A, P), F.sub(Q, B))
            n2 = F.mul(F.sub(A, Q), F.sub(B, P))
            den = F.mul(F.sub(P, Q), F.sub(B, A))
            good = (F.add(n1, n2) == den  # Pluecker: A_1 + A_2 = 1
                    and F.ord(n1) - F.ord(den) == -(iab + ipq)
                    and F.ord(n2) - F.ord(den) == -(iab + ipq)
                    and iab + ipq >= target
                    and first_diff(a, pp) == 0 and first_diff(qq, b) == 0
                    and F.ord(F.sub(A, P)) == -k)  # |a - p|_v = e^(g_v), so N_v = r_v log|pi^-1| <= r_v g_v
            tot += 1
            ok += good
        batch(ok, tot, label + ": P5 both cross-ratios have ord = -(i_ab + i_pq) <= -(m+1)(d-1)k; Pluecker; |a-p| = e^g")
        min_ab = min(first_diff(a, b) for key in keys[:3] for G in grp[key] for a, b in combinations(G, 2))
        min_pq = min(first_diff(a, b) for key in keys[:3] for a, b in combinations(cls[key], 2))
        LOG.check(min_ab == Lj[m] and min_pq == Lj[1] and min_ab + min_pq == target,
                  "%s: the bound (m+1)(d-1) g_v is attained (min i_ab = %d, min i_pq = %d)" % (label, min_ab, min_pq))
        row["gain"] = Fr(min_ab + min_pq, k)
        row["quads"] = tot
    rows.append(row)
    return row


def existence_tests(rng):
    """(i) E_1(K_v) is nonempty iff ord(c) = -kd and -c pi^(kd) is a d-th power residue (tame places);
    (ii) if d does not divide ord(c) there is no K_v-point in E_1 at all (Lemma 3.9(b) is vacuous there)."""
    configs = [
        (LocalNF("eis", 3), 2, 1, None), (LocalNF("eis", 5), 2, 1, None), (LocalNF("eis", 7), 2, 2, None),
        (LocalNF("eis", 7), 3, 1, None), (LocalNF("eis", 13), 3, 1, None), (LocalNF("eis", 5), 4, 1, None),
        (LocalNF("eis", 13), 4, 1, None), (LocalNF("eis", 11), 5, 1, [1, 2, 10]),
        (LocalNF("inert2", 2, r=1, s=1), 3, 1, None), (LocalNF("inert2", 3, r=0, s=1), 2, 1, None),
        (LocalNF("inert2", 3, r=0, s=1), 4, 1, None), (LocalNF("eis", 3, e=2), 2, 1, None),
        (LocalNF("eis", 5, e=2), 4, 1, None), (LocalNF("eis", 7, e=3), 3, 1, None),
        (LocalNF("eis", 3, e=3), 2, 1, None),
    ]
    nu = npos = 0
    for F, d, k, which in configs:
        g = gcd(d, F.q - 1)
        L1 = k * (d - 1)
        digs = F.digits()[1:]
        if which is not None:
            digs = [F.const(w) for w in which]
        cnt_pow = 0
        for u in digs:
            c = c_from_unit(F, u, k * d)
            n = len(loc.census_bruteforce(F, d, c, 1, k, L1))
            ispow = unit_power_residue(F, u, d)
            LOG.check(n == (g if ispow else 0),
                      "existence: %s d=%d u=%s: %d rational level-1 disks, d-th power residue: %s" % (F.name(), d, fmt_elt(u), n, ispow))
            nu += 1
            npos += ispow
            cnt_pow += ispow
        if which is None:
            LOG.check(cnt_pow == (F.q - 1) // g, "existence: %s d=%d: number of d-th power residue classes" % (F.name(), d))
    # (ii)
    nempty = 0
    cases = [
        (LocalNF("eis", 3), 2, -1), (LocalNF("eis", 3), 2, -3), (LocalNF("eis", 5), 2, -1), (LocalNF("eis", 7), 3, -1),
        (LocalNF("eis", 7), 3, -2), (LocalNF("eis", 7), 3, -4), (LocalNF("eis", 5), 4, -2), (LocalNF("eis", 5), 4, -6),
        (LocalNF("eis", 3, e=2), 2, -1), (LocalNF("eis", 3, e=2), 2, -3), (LocalNF("eis", 3, e=2), 4, -2),
        (LocalNF("eis", 7, e=3), 3, -1), (LocalNF("eis", 7, e=3), 3, -2), (LocalNF("eis", 3, e=3), 2, -1),
        (LocalNF("inert2", 2, r=1, s=1), 3, -1), (LocalNF("inert2", 3, r=0, s=1), 4, -2), (LocalNF("eis", 2), 2, -1),
        (LocalNF("eis", 2), 2, -3), (LocalNF("eis", 2, e=2), 2, -1), (LocalNF("eis", 3), 3, -1), (LocalNF("eis", 3), 3, -2),
    ]
    for F, d, oc in cases:
        assert oc % d != 0
        for u in F.digits()[1:3]:
            c = F.neg(F.mul(u, F.unif_pow(oc)))
            total = 0
            for o in range(oc - 1, 3):  # all conceivable orders of z, three digits each
                total += len(loc.census_bruteforce(F, d, c, 1, -o, 3))
            total += loc.in_E(F, c, c, d)  # z = 0: f(0) = c
            LOG.check(total == 0, "emptiness: %s d=%d ord(c)=%d: no K_v-point of E_1" % (F.name(), d, oc))
            nempty += 1
    return nu, npos, nempty


def wild_case(F, d, c, m, extra, rows):
    p, q = F.p, F.q
    assert d % p == 0
    oc = F.ord(c)
    assert oc < 0 and oc % d == 0
    k = -oc // d
    od = F.e * loc.vp_int(d, p)  # ord_pi(d)
    g = gcd(d, q - 1)
    label = "WILD %s d=%d c=%s m=%d" % (F.name().split(" (")[0], d, fmt_elt(c), m)
    Lj = [k * j * (d - 1) for j in range(m + 1)]
    pts = loc.census_bruteforce(F, d, c, m, k, Lj[m] + extra)
    cnt = Counter(t[:Lj[m]] for t in pts)
    LOG.check(all(v == q ** extra for v in cnt.values()), label + ": prefix classes of length L_m are full (universal)")
    levels = {}
    for j in range(1, m + 1):
        levels[j] = sorted(cnt) if j == m else loc.census_bruteforce(F, d, c, j, k, Lj[j])
    for j in range(1, m):
        # E_m is contained in E_j; at a wild place a rational class of E_j may contain no K_v-point of E_m
        LOG.check(set(t[:Lj[j]] for t in pts) <= set(levels[j]), label + ": E_m(K_v) lies in E_%d(K_v)" % j)
    d1 = []
    for j in (1, 2):
        if j > m:
            break
        thr = max(0, j * k * (d - 1) - j * od)
        ncl = len(set(t[:thr] for t in levels[j]))
        d1.append((thr, ncl))
        LOG.check(ncl <= d ** j, "%s: (D1) E_%d(K_v) lies in %d <= d^%d classes at digit %d" % (label, j, ncl, j, thr))
    ncl_tame = [len(levels[j]) for j in range(1, m + 1)]
    sp = spectrum_of(levels[m])
    allowed = set(Lj[:m])
    fails = any(ncl_tame[j - 1] != g ** j for j in range(1, m + 1)) or not (set(sp) <= allowed)
    if d == 2 and k > 2 * od:
        # proven: two components of radius 1/|2| at distance |2|R, so 2 q^ord(2) classes at digit L_1, never g = 1
        LOG.check(fails, label + ": the tame structure (g^j disks, split digits in {L_j}) fails, as it must")
    row = dict(field=F.name().split(" (")[0], d=d, c=fmt_elt(c), k=k, od=od, g=g, m=m, ncl=ncl_tame, d1=d1,
               spec=sorted(sp), allowed=sorted(allowed), gain=None, fails=fails)
    if d == 2 and k > 2 * od and m == 1:
        # proven structure: E_1 = D(rho, 1/|2|) u D(-rho, 1/|2|), two disjoint disks at distance |2| R
        t1 = k - od
        pts1 = loc.census_bruteforce(F, d, c, 1, k, Lj[1] + 1)
        comp = defaultdict(list)
        for t in pts1:
            comp[t[:t1]].append(t)
        keys = sorted(comp)
        LOG.check(len(keys) == 2 and first_diff(keys[0], keys[1]) == od,
                  label + ": two components, first differing digit = ord(2) = %d (distance |2|R < R)" % od)
        LOG.check(all(len(v) == q ** (Lj[1] + 1 - t1) for v in comp.values()),
                  label + ": each component is the full ball of radius 1/|2|_v (digit %d)" % t1)
        mins = [min(first_diff(a, b) for a, b in combinations(comp[key], 2)) for key in keys]
        gain = mins[0] + mins[1] - 2 * od
        LOG.check(mins == [t1, t1] and gain == 2 * k - 4 * od and gain < 2 * k,
                  "%s: minimal gain = %d < tame bound (m+1)(d-1)k = %d" % (label, gain, 2 * k))
        # the extremal quadruple, exact field arithmetic
        table = loc.digit_table(F, k, Lj[1] + 1)
        a, b = next((x, y) for x, y in combinations(comp[keys[0]], 2) if first_diff(x, y) == t1)
        pp, qq = next((x, y) for x, y in combinations(comp[keys[1]], 2) if first_diff(x, y) == t1)
        A, B, P, Q = (loc.grid_point(F, t, k, table) for t in (a, b, pp, qq))
        n1 = F.mul(F.sub(A, P), F.sub(Q, B))
        den = F.mul(F.sub(P, Q), F.sub(B, A))
        LOG.check(F.ord(n1) - F.ord(den) == -(2 * k - 4 * od), label + ": extremal cross-ratio has ord = -(2k - 4 ord 2)")
        row["gain"] = (gain, 2 * k)
    rows.append(row)
    return row


def lemma39c(rng):
    """Lemma 3.9(c): n_j > N/(2d) for all j  ==>  #quadruples >= tau_m N^4, tau_m = (d-1)/(16 d^(m+2)).
    (1) exhaustive minimisation over all integer distributions (n_1..n_d), using the exact minimum
        b(a+1)^2 + (D'-b)a^2 of sum_i n_{j,i}^2 over splittings of n_j into D' = d^(m-1) level-m disks;
    (2) brute-force validation of the counting formula on random point sets on the d-ary tree."""

    def comps(N, parts, lo):
        if parts == 1:
            if N >= lo:
                yield (N,)
            return
        for first in range(lo, N - lo * (parts - 1) + 1):
            for rest in comps(N - first, parts - 1, lo):
                yield (first,) + rest

    def minsq(n, Dm):
        a, b = divmod(n, Dm)
        return b * (a + 1) ** 2 + (Dm - b) * a * a

    out = []
    nconf = 0
    for d, Nmax in ((2, 120), (3, 72), (4, 48), (5, 40)):
        relax = Fr((d - 1) * (2 * d + 5), 16 * d ** 3)
        for m in (1, 2, 3):
            tau = Fr(d - 1, 16 * d ** (m + 2))
            Dm = d ** (m - 1)
            worst = None
            okc = totc = 0
            for N in range(d, Nmax + 1):
                lo = N // (2 * d) + 1  # n_j > N/(2d)
                for comp in comps(N, d, lo):
                    S2 = sum(n * n for n in comp)
                    Qmin = sum(minsq(n, Dm) * (S2 - n * n) for n in comp)
                    S22 = S2 * S2 - sum(n ** 4 for n in comp)
                    totc += 2
                    okc += (Qmin > tau * N ** 4) + (S22 > relax * N ** 4)
                    r = Fr(Qmin, N ** 4) / tau
                    if worst is None or r < worst[0]:
                        worst = (r, N, comp)
            batch(okc, totc, "3.9(c) exhaustive d=%d m=%d: Q > tau_m N^4 and sum_{j!=l} n_j^2 n_l^2 > (d-1)(2d+5)/(16 d^3) N^4" % (d, m))
            nconf += totc // 2
            out.append((d, m, float(worst[0]), worst[1], worst[2]))
    # brute-force validation of the formula on actual point sets (leaves = level-m disks, several points each)
    ok = tot = 0
    for _ in range(60):
        d = rng.choice((2, 3))
        m = rng.choice((1, 2, 3))
        N = rng.randint(4, 13)
        leaves = [rng.randrange(d ** m) for _ in range(N)]
        top = [x // d ** (m - 1) for x in leaves]
        brute = 0
        for a in range(N):
            for b in range(N):
                if leaves[a] != leaves[b]:
                    continue
                for pp in range(N):
                    if top[pp] == top[a]:
                        continue
                    for qq in range(N):
                        brute += top[qq] == top[pp]
        nl = Counter(leaves)
        nt = Counter(top)
        formula = sum(sum(v * v for x, v in nl.items() if x // d ** (m - 1) == j) * sum(nt[l] ** 2 for l in nt if l != j)
                      for j in nt)
        tot += 1
        ok += brute == formula
        if all(nt.get(j, 0) * 2 * d > N for j in range(d)):
            tot += 1
            ok += brute * 16 * d ** (m + 2) > (d - 1) * N ** 4
    batch(ok, tot, "3.9(c): brute-force quadruple counts on random point sets agree with the formula and exceed tau_m N^4")
    return out, nconf


def section4(rng):
    P = LOG.P
    P("")
    P("=" * 100)
    P("SECTION 4.  Lemma 3.9 on explicit K_v-rational trees of f = z^d + c  (exact field arithmetic)")
    P("   digits: z = sum a_i pi^(i-k), ord(c) = -kd, L_j = k j (d-1), g = gcd(d, q-1), g_v = k log|pi^-1|_v")
    Q = lambda p_: LocalNF("eis", p_)
    rows = []
    one = lambda F: F.one()
    plan = [
        # (field, d, unit u, k, list of (m, extra, method))
        (Q(3), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute"), (4, 1, "brute"), (5, 1, "brute")]),
        (Q(3), 2, 1, 2, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (Q(3), 2, 1, 3, [(2, 1, "brute")]),
        (Q(5), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute"), (4, 1, "brute")]),
        (Q(5), 2, 4, 1, [(2, 1, "brute")]),
        (Q(5), 2, 2, 1, [(2, 1, "brute")]),  # u = 2 is not a square mod 5: empty tree
        (Q(7), 3, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "pruned")]),
        (Q(7), 3, 6, 1, [(2, 1, "pruned")]),
        (Q(7), 3, 2, 1, [(1, 1, "brute")]),  # not a cube mod 7: empty
        (Q(13), 3, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (Q(5), 4, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (Q(13), 4, 1, 1, [(1, 1, "pruned")]),
        (Q(11), 5, 1, 1, [(1, 1, "pruned"), (2, 1, "pruned")]),
        (Q(7), 6, 1, 1, [(1, 1, "pruned")]),
        # residue characteristic smaller than d but not dividing d (excluded by the report's "p > d", fine for v ∤ d)
        (Q(3), 4, 1, 1, [(1, 1, "brute"), (2, 1, "brute")]),
        (Q(2), 3, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (Q(5), 6, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (Q(7), 4, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (LocalNF("inert2", 2, r=1, s=1), 3, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (LocalNF("inert2", 3, r=0, s=1), 4, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (LocalNF("inert2", 3, r=0, s=1), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        # ramified K_v/Q_p, v(c) = -d (k = 1) and v(c) = -2d, -3d
        (LocalNF("eis", 3, e=2), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute"), (4, 1, "brute")]),
        (LocalNF("eis", 3, e=2), 2, 1, 2, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (LocalNF("eis", 3, e=2), 4, 1, 1, [(1, 1, "brute"), (2, 1, "brute")]),
        (LocalNF("eis", 3, e=2, u=-1), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (LocalNF("eis", 5, e=2), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute")]),
        (LocalNF("eis", 5, e=2), 4, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (LocalNF("eis", 7, e=3), 3, 1, 1, [(1, 1, "brute"), (2, 1, "pruned")]),
        (LocalNF("eis", 3, e=3), 2, 1, 1, [(1, 1, "brute"), (2, 1, "brute"), (3, 1, "brute"), (4, 1, "brute")]),
        (LocalNF("eis", 3, e=3), 2, 1, 3, [(1, 1, "brute"), (2, 1, "brute")]),
        (LocalNF("eis", 2, e=2), 3, 1, 1, [(1, 1, "brute"), (2, 1, "brute")]),
        (LocalNF("eis", 2, e=3), 3, 1, 1, [(1, 1, "brute"), (2, 1, "brute")]),
    ]
    for F, d, u, k, runs in plan:
        c = c_from_unit(F, F.const(u), k * d)
        for m, extra, method in runs:
            tame_case(F, d, c, m, extra, rng, method, rows)
    P("   tame places (p does not divide d): %d censuses" % len(rows))
    P("   %-22s %-2s %-12s %-2s %-2s %-2s %-2s %-7s %-16s %-10s %-9s %-7s %-5s" % (
        "field", "d", "c", "e", "k", "g", "m", "census", "rational disks", "min gain", "(m+1)(d-1)", "N/(r g)", "quads"))
    for r in rows:
        P("   %-22s %-2d %-12s %-2d %-2d %-2d %-2d %-7s %-16s %-10s %-9d %-7s %-5d" % (
            r["field"], r["d"], r["c"], r["e"], r["k"], r["g"], r["m"], r["method"],
            ",".join(str(x) for x in r["disks"]) if r["pow"] else "none (non-residue)",
            ("%s g_v" % r["gain"]) if r["gain"] is not None else ("-" if r["pow"] else "vacuous"),
            (r["m"] + 1) * (r["d"] - 1), "1/%d" % r["k"], r["quads"]))
    P("   (rational disks = number of level-1..m disks containing K_v-points, predicted g^j; 'min gain' = minimum over")
    P("    all census quadruples of log|cross-ratio|_v, which equals the bound of Lemma 3.9(b) in every case with g >= 2;")
    P("    for g = 1 there is a single rational level-1 disk and Lemma 3.9(b) is vacuous over K_v.)")
    nu, npos, nempty = existence_tests(rng)
    P("   existence: %d parameters c = -u pi^(-kd) in 15 fields: E_1(K_v) nonempty exactly for the %d d-th power residues u," % (nu, npos))
    P("   with exactly g rational level-1 disks;  %d parameters with d not dividing ord(c) (incl. ord(c) = -1 in ramified" % nempty)
    P("   fields): no K_v-point in E_1, so Lemma 3.9(b) is vacuous there and no loophole arises from d not dividing v(c).")
    # wild places
    wrows = []
    wplan = [
        (Q(2), 2, 3, [(1, 1), (2, 1), (3, 1)]), (Q(2), 2, 4, [(1, 1), (2, 1)]), (Q(2), 2, 1, [(1, 1), (2, 1)]),
        (Q(2), 2, 2, [(1, 1), (2, 1)]),
        (LocalNF("eis", 2, e=2), 2, 6, [(1, 1), (2, 1)]), (LocalNF("inert2", 2, r=1, s=1), 2, 3, [(1, 1), (2, 1)]),
        (Q(2), 4, 1, [(1, 1), (2, 1)]), (Q(2), 4, 2, [(1, 1), (2, 1)]), (Q(2), 6, 1, [(1, 1)]),
        (Q(3), 3, 1, [(1, 1), (2, 1), (3, 1)]), (LocalNF("eis", 3, e=2, u=-1), 3, 2, [(1, 1), (2, 1)]),
        (Q(3), 6, 1, [(1, 1)]),
    ]
    for F, d, k, runs in wplan:
        c = c_from_unit(F, F.one(), k * d)
        for m, extra in runs:
            wild_case(F, d, c, m, extra, wrows)
    P("   wild places (p | d): %d censuses.  Lemma 3.9 does NOT hold there (hypothesis v ∤ d is necessary):" % len(wrows))
    P("   %-22s %-2s %-10s %-2s %-6s %-2s %-2s %-18s %-22s %-16s %-9s %-8s" % (
        "field", "d", "c", "k", "ord(d)", "g", "m", "classes at L_1..m", "split digits (tame)", "(D1) thr:classes", "min gain", "tame?"))
    for r in wrows:
        P("   %-22s %-2d %-10s %-2d %-6d %-2d %-2d %-18s %-22s %-16s %-9s %-8s" % (
            r["field"], r["d"], r["c"], r["k"], r["od"], r["g"], r["m"], ",".join(str(x) for x in r["ncl"]),
            "%s (%s)" % (",".join(str(x) for x in r["spec"]) or "-", ",".join(str(x) for x in r["allowed"])),
            " ".join("%d:%d" % t for t in r["d1"]),
            ("%d < %d" % r["gain"]) if r["gain"] else "-", "violated" if r["fails"] else "not seen"))
    P("   ('classes at L_j': number of digit-prefix classes of length L_j meeting E_j(K_v), tame prediction g^j;")
    P("    'split digits': first differing digits between classes of E_m(K_v), tame prediction in brackets;")
    P("    '(D1) thr:classes': E_j(K_v) meets at most d^j balls of digit-radius thr = j k (d-1) - j ord(d), j = 1, 2;")
    P("    'min gain': for d = 2, k > 2 ord(2): E_1 = D(rho,1/|2|) u D(-rho,1/|2|) at distance |2|R, and the minimal")
    P("    log|cross-ratio| in units of log|pi^-1| is 2k - 4 ord(2), strictly below the tame bound 2k;")
    P("    'tame?': whether the K_v-rational census contradicts the tame structure of Lemma 3.9(a).)")
    # explicit counterexample over Q_2, checkable by hand
    cq = Fr(-1, 64)
    f = lambda z: z * z + cq
    a, b, pp, qq = Fr(1, 8), Fr(5, 8), Fr(-1, 8), Fr(3, 8)
    v2 = lambda x: loc.vp_frac(x, 2)
    inE = lambda w: w == 0 or 2 * v2(w) >= v2(cq)
    cr = (a - pp) * (qq - b) / ((pp - qq) * (b - a))
    LOG.check(all(inE(f(z)) for z in (a, b, pp, qq)) and v2(b - a) == -1 and v2(qq - pp) == -1 and v2(a - pp) == -2
              and cr == Fr(1, 4) and -v2(cr) == 2 and 2 < 2 * 1 * 3,
              "explicit wild counterexample over Q_2: f = z^2 - 1/64, (a,b,p,q) = (1/8,5/8,-1/8,3/8)")
    P("   explicit: f = z^2 - 1/64 over Q_2, g_v = 3 log 2, E_1 = D(1/8,2) u D(-1/8,2); (a,b,p,q) = (1/8,5/8,-1/8,3/8)")
    P("   gives cross-ratio 1/4, log|.|_2 = 2 log 2 < (m+1)(d-1) g_v = 6 log 2.")
    out, nconf = lemma39c(rng)
    P("   Lemma 3.9(c): %d integer distributions (n_1..n_d) with all n_j > N/(2d), exhaustive; Q >= tau_m N^4 always." % nconf)
    P("   %-3s %-3s %-22s %-10s %-s" % ("d", "m", "min Q/(tau_m N^4)", "2d+5", "attained at N, (n_j)"))
    for d, m, r, N, comp in out:
        P("   %-3d %-3d %-22.4f %-10d N=%d %s" % (d, m, r, 2 * d + 5, N, comp))
    P("   (the count of the report is valid with room to spare: over real distributions the infimum of Q/(tau_m N^4)")
    P("    is 2d+5, approached when d-1 of the level-1 disks carry the minimal mass N/(2d); integrality only helps.)")
