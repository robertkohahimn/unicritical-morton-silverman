#!/usr/bin/env python3
"""ref1_local.py -- exact arithmetic in number fields with one distinguished place, brute-force censuses of
the K_v-rational part of the tower E_m = f^-m(D(0,|c|^(1/d))) for f = z^d + c, and exact local canonical
heights over Q_p.  Standard library only.

Two kinds of fields are implemented, both with a single place v above p (so K_v is the completion and
r_v = 1):
  'eis'    K = Q[pi]/(pi^e - u p), u = +-1   (Eisenstein: totally ramified, e_v = e, f_v = 1; e = 1 is Q)
           ord_pi(sum a_i pi^i) = min_i (e v_p(a_i) + i)   (the terms have pairwise distinct valuations mod e)
  'inert2' K = Q[w]/(w^2 + r w + s) with x^2 + r x + s irreducible mod p (p inert, e_v = 1, f_v = 2)
           ord(a + b w) = min(v_p(a), v_p(b))               ({1, w} is a Z_p-basis of the local integers)
Absolute values are normalised by |p|_v = 1/p, so log|x|_v = -ord(x) * log(p)/e.
"""
from fractions import Fraction as Fr
from math import gcd, log
import itertools
import random


def vp_int(n, p):
    n = abs(int(n))
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp_frac(x, p):
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


class LocalNF:
    def __init__(self, kind, p, e=1, u=1, r=None, s=None):
        self.kind, self.p = kind, p
        if kind == "eis":
            assert u in (1, -1) and e >= 1
            self.e, self.f, self.u, self.n = e, 1, u, e
        elif kind == "inert2":
            assert all((x * x + r * x + s) % p != 0 for x in range(p)), "p is not inert"
            self.e, self.f, self.r, self.s, self.n = 1, 2, r, s, 2
        else:
            raise ValueError(kind)
        self.q = p ** self.f  # residue field size
        self.log_unif = log(p) / self.e  # log|pi^-1|_v
        self._pow = {}

    # -- elements are tuples of Fractions
    def zero(self):
        return (Fr(0),) * self.n

    def one(self):
        return (Fr(1),) + (Fr(0),) * (self.n - 1)

    def const(self, a):
        return (Fr(a),) + (Fr(0),) * (self.n - 1)

    def is_zero(self, x):
        return all(t == 0 for t in x)

    def add(self, x, y):
        return tuple(a + b for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple(a - b for a, b in zip(x, y))

    def neg(self, x):
        return tuple(-a for a in x)

    def mul(self, x, y):
        if self.kind == "eis":
            e = self.e
            if e == 1:
                return (x[0] * y[0],)
            res = [Fr(0)] * (2 * e - 1)
            for i, a in enumerate(x):
                if a:
                    for j, b in enumerate(y):
                        if b:
                            res[i + j] += a * b
            up = self.u * self.p
            for i in range(2 * e - 2, e - 1, -1):
                if res[i]:
                    res[i - e] += up * res[i]
            return tuple(res[:e])
        a, b = x
        c, d = y
        bd = b * d
        return (a * c - self.s * bd, a * d + b * c - self.r * bd)

    def pow(self, x, k):
        result = self.one()
        base = x
        while k:
            if k & 1:
                result = self.mul(result, base)
            k >>= 1
            if k:
                base = self.mul(base, base)
        return result

    def unif(self):
        if self.kind == "eis":
            if self.e == 1:
                return (Fr(self.u * self.p),)
            return (Fr(0), Fr(1)) + (Fr(0),) * (self.e - 2)
        return (Fr(self.p), Fr(0))

    def unif_inv(self):
        if self.kind == "eis":
            if self.e == 1:
                return (Fr(1, self.u * self.p),)
            v = [Fr(0)] * self.e
            v[self.e - 1] = Fr(1, self.u * self.p)  # pi^-1 = pi^(e-1) / (u p)
            return tuple(v)
        return (Fr(1, self.p), Fr(0))

    def unif_pow(self, k):
        if k not in self._pow:
            self._pow[k] = self.pow(self.unif(), k) if k >= 0 else self.pow(self.unif_inv(), -k)
        return self._pow[k]

    def ord(self, x):
        """Normalised valuation (ord(pi) = 1) of a nonzero element."""
        p = self.p
        if self.kind == "eis":
            vals = [self.e * vp_frac(a, p) + i for i, a in enumerate(x) if a != 0]
        else:
            vals = [vp_frac(a, p) for a in x if a != 0]
        assert vals, "ord(0)"
        return min(vals)

    def digits(self):
        """Representatives of the residue field, zero first."""
        if self.kind == "eis":
            return [self.const(a) for a in range(self.p)]
        return [(Fr(a), Fr(b)) for a in range(self.p) for b in range(self.p)]

    def name(self):
        if self.kind == "eis":
            if self.e == 1:
                return "Q_%d" % self.p
            return "Q_%d(pi), pi^%d = %s%d" % (self.p, self.e, "-" if self.u < 0 else "", self.p)
        return "Q_%d(w), w^2%+dw%+d = 0 (unramified, residue field F_%d)" % (self.p, self.r, self.s, self.q)


# ------------------------------------------------------------------------------------- tower censuses


def iterate(F, z, c, d, m):
    for _ in range(m):
        z = F.add(F.pow(z, d), c)
    return z


def in_E(F, w, c, d):
    """w in E = D(0, |c|^(1/d))  <=>  d ord(w) >= ord(c)   (w = 0 included)."""
    return F.is_zero(w) or d * F.ord(w) >= F.ord(c)


def grid_point(F, idx, k, table):
    z = F.zero()
    for i, a in enumerate(idx):
        if a:
            z = F.add(z, table[i][a])
    return z


def digit_table(F, k, L):
    digs = F.digits()
    return [[F.mul(dg, F.unif_pow(i - k)) for dg in digs] for i in range(L)]


def census_bruteforce(F, d, c, m, k, L):
    """All grid points z = sum_{i<L} a_i pi^(i-k), a_0 != 0, with f^m(z) in E.  No structural assumption.
    Returns a list of digit tuples."""
    table = digit_table(F, k, L)
    nd = len(table[0])
    out = []
    for idx in itertools.product(range(nd), repeat=L):
        if idx[0] == 0:
            continue
        if in_E(F, iterate(F, grid_point(F, idx, k, table), c, d, m), c, d):
            out.append(idx)
    return out


def census_pruned(F, d, c, m, k, extra, rng, n_spot=60):
    """Level-by-level census in the tame case.  Level j keeps the digit prefixes of length L_j = k j (d-1)
    whose zero-padded representative lies in E_j.  The assumption that membership in E_j depends only on
    that prefix is spot-checked on random completions of kept and of rejected prefixes (returned counts)."""
    step = k * (d - 1)
    Lm = step * m
    table = digit_table(F, k, Lm + extra)
    nd = len(table[0])
    kept = [()]
    spot_ok = spot_total = 0
    for j in range(1, m + 1):
        new, rejected = [], []
        for pre in kept:
            for ext in itertools.product(range(nd), repeat=step):
                idx = pre + ext
                if idx[0] == 0:
                    continue
                if in_E(F, iterate(F, grid_point(F, idx, k, table), c, d, j), c, d):
                    new.append(idx)
                else:
                    rejected.append(idx)
        for pool, expect in ((new, True), (rejected, False)):
            for _ in range(min(n_spot, len(pool))):
                idx = rng.choice(pool)
                tail = tuple(rng.randrange(nd) for _ in range(Lm + extra - len(idx)))
                z = grid_point(F, idx + tail, k, table)
                spot_total += 1
                spot_ok += in_E(F, iterate(F, z, c, d, j), c, d) == expect
        kept = new
    pts = [pre + ext for pre in kept for ext in itertools.product(range(nd), repeat=extra)]
    return pts, spot_ok, spot_total


def first_diff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return None


# ------------------------------------------------------------------------- exact local heights over Q_p


def lambda_hat_p(x, c, d, p, depth):
    """Local canonical height of x in Q for f = z^d + c at the prime p, in units of log p.
    R = max(1,|c|_p)^(1/d).  If |f^j(x)|_p > R for some j <= depth, then lambda(f^j x) = log|f^j x|_p and the
    exact value log_p|f^j(x)|_p / d^j is returned with flag True.  Otherwise f^depth(x) lies in D(0,R), so
    0 <= lambda(x) <= d^-depth log_p R, and (0, False) is returned (a lower bound)."""
    c = Fr(c)
    G = Fr(max(0, -vp_frac(c, p)), d) if c != 0 else Fr(0)
    z = Fr(x)
    for j in range(depth + 1):
        if z != 0:
            lz = -vp_frac(z, p)
            if lz > G:
                return Fr(lz, d ** j), True
        if j < depth:
            z = z ** d + c
    return Fr(0), False


def self_test():
    cnt = 0
    rng = random.Random(1)
    # Eisenstein field Q(sqrt 3): pi^2 = 3
    F = LocalNF("eis", 3, e=2)
    pi = F.unif()
    assert F.mul(pi, pi) == F.const(3) and F.ord(pi) == 1 and F.ord(F.const(3)) == 2
    assert F.mul(F.unif_pow(-3), F.unif_pow(3)) == F.one() and F.ord(F.unif_pow(-3)) == -3
    cnt += 2
    # multiplicativity and the ultrametric inequality of ord on random elements of several fields
    fields = [LocalNF("eis", 3, e=2), LocalNF("eis", 3, e=3), LocalNF("eis", 3, e=2, u=-1), LocalNF("eis", 5, e=1),
              LocalNF("eis", 2, e=3), LocalNF("inert2", 2, r=1, s=1), LocalNF("inert2", 3, r=0, s=1)]
    for F in fields:
        for _ in range(300):
            x = tuple(Fr(rng.randint(-40, 40), rng.randint(1, 40)) for _ in range(F.n))
            y = tuple(Fr(rng.randint(-40, 40), rng.randint(1, 40)) for _ in range(F.n))
            if F.is_zero(x) or F.is_zero(y):
                continue
            assert F.ord(F.mul(x, y)) == F.ord(x) + F.ord(y), (F.name(), x, y)
            s = F.add(x, y)
            if not F.is_zero(s):
                assert F.ord(s) >= min(F.ord(x), F.ord(y))
                if F.ord(x) != F.ord(y):
                    assert F.ord(s) == min(F.ord(x), F.ord(y))
            cnt += 1
    # local heights: f = z^2 - 1/9 at p = 3: lambda(0) = (1/2) log|c| = 1 (units of log 3); lambda(1/3) = 0-ish
    v, ex = lambda_hat_p(0, Fr(-1, 9), 2, 3, 6)
    assert ex and v == 1
    v, ex = lambda_hat_p(Fr(1, 27), Fr(-1, 9), 2, 3, 6)
    assert ex and v == 3
    cnt += 2
    return cnt


if __name__ == "__main__":
    print("ref1_local self test: %d assertions passed" % self_test())
