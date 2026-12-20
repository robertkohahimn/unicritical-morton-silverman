#!/usr/bin/env python3
"""ref1_nf.py -- exact arithmetic toolkit for the referee checks (standard library only).

Contents
  * integers: sieve, p-adic valuations, deterministic Miller-Rabin (n < 3.3e24), Pollard-Brent rho
  * polynomials over Q (lists, index = degree): division, gcd, resultant, discriminant
  * F_p[x]: distinct-degree factorisation, used for a rigorous irreducibility certificate over Q
  * number fields Q[x]/(H): multiplication, minimal polynomials, complex embeddings
  * Round 2 (Zassenhaus) maximal orders: exact field discriminants and p-radicals
  * Mahler measures: rigorous two-sided enclosures by exact Graeffe root squaring
  * archimedean escape rates of z^d + c

Everything that is an integer or a rational number is computed exactly.  Floating point is used only for
logarithms and for archimedean quantities; every float comparison in the callers carries an explicit guard.
"""
from fractions import Fraction as Fr
from math import gcd, isqrt, log, comb
import cmath
import math

# ----------------------------------------------------------------------------------------------- integers


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


SMALL_PRIMES = sieve(30000)
MR_LIMIT = 3317044064679887385961981  # Miller-Rabin with the first 13 prime bases is a proof below this


def vp(n, p):
    """p-adic valuation of a nonzero integer."""
    n = abs(int(n))
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp_frac(x, p):
    x = Fr(x)
    assert x != 0
    return vp(x.numerator, p) - vp(x.denominator, p)


def is_probable_prime(n):
    """Miller-Rabin with bases 2..41.  A proof of primality for n < MR_LIMIT."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in bases:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_brent(n, max_iter=200000):
    if n % 2 == 0:
        return 2
    for c in (1, 3, 5, 7):
        y, r, q, g = 2, 1, 1, 1
        it = 0
        x = ys = y
        m = 128
        while g == 1 and it <= max_iter:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
                it += m
                if it > max_iter:
                    break
            r *= 2
        if g == n:
            g = 1
            guard = 0
            while g == 1 and guard < 4 * m * 64:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
                guard += 1
        if 1 < g < n:
            return g
    return None


def factorize(n):
    """Return (factors, complete).  factors: dict prime -> exponent.  If complete is False, some key is a
    composite cofactor that Pollard rho failed to split within its budget, or a probable prime >= MR_LIMIT."""
    n = abs(int(n))
    f = {}
    if n < 2:
        return f, True
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    complete = True
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            if m >= MR_LIMIT:
                complete = False
            f[m] = f.get(m, 0) + 1
            continue
        r = isqrt(m)
        if r * r == m:
            stack += [r, r]
            continue
        dd = pollard_brent(m)
        if dd is None:
            complete = False
            f[m] = f.get(m, 0) + 1
        else:
            stack += [dd, m // dd]
    return f, complete


def squarefree_part(n):
    """n = s * t^2 with s squarefree (sign kept in s).  Exact for the sizes used here."""
    sgn = -1 if n < 0 else 1
    f, complete = factorize(abs(n))
    assert complete
    s, t = 1, 1
    for p, e in f.items():
        if e % 2:
            s *= p
        t *= p ** (e // 2)
    return sgn * s, t


def is_square_int(n):
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


def is_square_frac(x):
    x = Fr(x)
    return x >= 0 and is_square_int(x.numerator) and is_square_int(x.denominator)


# ------------------------------------------------------------------------------- polynomials over Q (index = degree)


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def psub(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return ptrim(res)


def pdivmod(a, b):
    a = [Fr(x) for x in a]
    b = ptrim([Fr(x) for x in b])
    assert b, "division by zero polynomial"
    q = [Fr(0)] * max(0, len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        coef = a[i + len(b) - 1] / b[-1]
        q[i] = coef
        if coef:
            for j in range(len(b)):
                a[i + j] -= coef * b[j]
    return ptrim(q), ptrim(a[: len(b) - 1])


def pgcd(a, b):
    a = ptrim([Fr(x) for x in a])
    b = ptrim([Fr(x) for x in b])
    while b:
        _, r = pdivmod(a, b)
        a, b = b, r
    if not a:
        return []
    return [x / a[-1] for x in a]


def pderiv(a):
    return ptrim([i * a[i] for i in range(1, len(a))])


def peval(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


def primitive_int(a):
    """Scale a nonzero rational polynomial to the primitive integer polynomial with positive leading coefficient."""
    a = ptrim([Fr(x) for x in a])
    assert a
    den = 1
    for x in a:
        den = den * x.denominator // gcd(den, x.denominator)
    ints = [int(x * den) for x in a]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    ints = [x // g for x in ints]
    if ints[-1] < 0:
        ints = [-x for x in ints]
    return ints


def resultant(a, b):
    a = ptrim([Fr(x) for x in a])
    b = ptrim([Fr(x) for x in b])
    if not a or not b:
        return Fr(0)
    da, db = len(a) - 1, len(b) - 1
    if db == 0:
        return b[0] ** da
    if da == 0:
        return a[0] ** db
    if da < db:
        return (-1) ** (da * db) * resultant(b, a)
    _, r = pdivmod(a, b)
    if not r:
        return Fr(0)
    dr = len(r) - 1
    return (-1) ** (da * db) * b[-1] ** (da - dr) * resultant(b, r)


def pdisc(a):
    a = ptrim(list(a))
    n = len(a) - 1
    assert n >= 1
    if n == 1:
        return Fr(1)
    res = resultant(a, pderiv(a))
    return (-1) ** (n * (n - 1) // 2) * res / a[-1]


def pdisc_int(a):
    d = pdisc(a)
    assert d.denominator == 1
    return int(d)


# ------------------------------------------------------------------------------------------- F_p[x]


def fp_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def fp_rem(a, f, p):
    a = [x % p for x in a]
    fp_trim(a)
    df = len(f) - 1
    inv = pow(f[-1], -1, p)
    while len(a) - 1 >= df and a:
        c = a[-1] * inv % p
        sh = len(a) - 1 - df
        for j in range(df + 1):
            a[sh + j] = (a[sh + j] - c * f[j]) % p
        fp_trim(a)
    return a


def fp_mulmod(a, b, f, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    return fp_rem(res, f, p)


def fp_powmod(a, e, f, p):
    result = [1]
    base = fp_rem(list(a), f, p)
    while e:
        if e & 1:
            result = fp_mulmod(result, base, f, p)
        e >>= 1
        if e:
            base = fp_mulmod(base, base, f, p)
    return result


def fp_gcd(a, b, p):
    a = fp_trim([x % p for x in a])
    b = fp_trim([x % p for x in b])
    while b:
        a, b = b, fp_rem(a, b, p)
    if a:
        inv = pow(a[-1], -1, p)
        a = [x * inv % p for x in a]
    return a


def fp_divexact(a, b, p):
    a = [x % p for x in a]
    q = [0] * (len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] * inv % p
        q[i] = c
        for j in range(len(b)):
            a[i + j] = (a[i + j] - c * b[j]) % p
    assert not fp_trim(a), "inexact division in F_p[x]"
    return q


def ddf_degrees(f, p):
    """Degrees of the irreducible factors of a squarefree f in F_p[x] (leading coefficient a unit mod p)."""
    f = fp_trim([x % p for x in f])
    inv = pow(f[-1], -1, p)
    f = [x * inv % p for x in f]
    degs = []
    k = 0
    h = [0, 1]
    while len(f) - 1 >= 2 * (k + 1):
        k += 1
        h = fp_powmod(h, p, f, p)
        diff = list(h) + [0] * max(0, 2 - len(h))
        diff[1] = (diff[1] - 1) % p
        g = fp_gcd(fp_trim(diff), f, p)
        dg = len(g) - 1
        if dg > 0:
            degs += [k] * (dg // k)
            f = fp_divexact(f, g, p)
            h = fp_rem(h, f, p) if len(f) > 1 else []
    if len(f) - 1 > 0:
        degs.append(len(f) - 1)
    return sorted(degs)


def certify_irreducible(G, max_primes=80):
    """Rigorous irreducibility certificate for a primitive integer polynomial G of degree n >= 1.
    Returns True  (certified irreducible: the factor-degree patterns modulo good primes admit no common
                   proper factor degree),
            False (reducible: not squarefree, or a rational root exists),
            None  (inconclusive; the caller must not use G)."""
    G = [int(x) for x in G]
    n = len(G) - 1
    if n == 1:
        return True
    disc = pdisc_int(G)
    if disc == 0:
        return False
    possible = set(range(1, n))
    used = 0
    for p in SMALL_PRIMES:
        if G[-1] % p == 0 or disc % p == 0:
            continue
        degs = ddf_degrees(G, p)
        assert sum(degs) == n
        sums = {0}
        for dg in degs:
            sums |= {s + dg for s in sums}
        possible &= sums
        if not possible:
            return True
        used += 1
        if used >= max_primes:
            break
    return None


def eisenstein_prime(G):
    """A prime p at which the integer polynomial G is Eisenstein, or None."""
    G = [int(x) for x in G]
    g = 0
    for x in G[:-1]:
        g = gcd(g, abs(x))
    if g <= 1:
        return None
    f, _ = factorize(g)
    for p in sorted(f):
        if is_probable_prime(p) and G[-1] % p != 0 and G[0] % (p * p) != 0:
            return p
    return None


# ---------------------------------------------------------------------------------- linear algebra (exact)


def mat_inv(A):
    n = len(A)
    M = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def mat_det(A):
    n = len(A)
    M = [[Fr(x) for x in row] for row in A]
    det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return det


def vec_mat(v, A):
    return [sum(v[i] * A[i][j] for i in range(len(v))) for j in range(len(A[0]))]


def nullspace_mod_p(M, p):
    """Basis of {x : M x = 0 mod p}; M is a list of rows."""
    rows = [[x % p for x in r] for r in M]
    ncols = len(rows[0])
    pivcols = []
    r = 0
    for c in range(ncols):
        if r == len(rows):
            break
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        pivcols.append(c)
        r += 1
    basis = []
    for fc in range(ncols):
        if fc in pivcols:
            continue
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-rows[i][fc]) % p
        basis.append(v)
    return basis


def hnf_rows(M):
    """Echelon Z-basis of the lattice spanned by the integer rows of M."""
    M = [list(r) for r in M]
    nrows, n = len(M), len(M[0])
    r = 0
    for col in range(n):
        while True:
            nz = [i for i in range(r, nrows) if M[i][col] != 0]
            if len(nz) <= 1:
                break
            piv = min(nz, key=lambda i: abs(M[i][col]))
            for i in nz:
                if i != piv:
                    q = M[i][col] // M[piv][col]
                    if q:
                        M[i] = [a - q * b for a, b in zip(M[i], M[piv])]
        nz = [i for i in range(r, nrows) if M[i][col] != 0]
        if nz:
            M[r], M[nz[0]] = M[nz[0]], M[r]
            if M[r][col] < 0:
                M[r] = [-a for a in M[r]]
            r += 1
    return M[:r]


# --------------------------------------------------------------------------------------- number fields


class NumberField:
    """K = Q[x]/(H), H monic with integer coefficients (index = degree); irreducibility is the caller's duty.
    Elements are lists of n Fractions: coordinates in the power basis 1, theta, ..., theta^(n-1)."""

    def __init__(self, H):
        self.H = [int(x) for x in H]
        assert self.H[-1] == 1
        self.n = len(self.H) - 1
        self._roots = None

    def zero(self):
        return [Fr(0)] * self.n

    def one(self):
        return [Fr(1)] + [Fr(0)] * (self.n - 1)

    def const(self, q):
        return [Fr(q)] + [Fr(0)] * (self.n - 1)

    def gen(self):
        if self.n == 1:
            return [Fr(-self.H[0])]
        return [Fr(0), Fr(1)] + [Fr(0)] * (self.n - 2)

    def add(self, a, b):
        return [x + y for x, y in zip(a, b)]

    def sub(self, a, b):
        return [x - y for x, y in zip(a, b)]

    def scale(self, q, a):
        return [Fr(q) * x for x in a]

    def reduce_poly(self, a):
        a = [Fr(x) for x in a]
        n = self.n
        while len(a) > n:
            c = a.pop()
            if c:
                sh = len(a) - n
                for j in range(n):
                    a[sh + j] -= c * self.H[j]
        return a + [Fr(0)] * (n - len(a))

    def mul(self, a, b):
        n = self.n
        res = [Fr(0)] * (2 * n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        res[i + j] += x * y
        return self.reduce_poly(res)

    def power(self, a, e):
        result = self.one()
        base = a
        while e:
            if e & 1:
                result = self.mul(result, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return result

    def minpoly(self, a):
        """Monic minimal polynomial over Q (list of Fractions, index = degree)."""
        n = self.n
        basis = []
        cur = self.one()
        for k in range(n + 1):
            vec = list(cur)
            comb_ = [Fr(0)] * (n + 1)
            comb_[k] = Fr(1)
            for pc, bv, bc in basis:
                if vec[pc] != 0:
                    f = vec[pc] / bv[pc]
                    vec = [x - f * y for x, y in zip(vec, bv)]
                    comb_ = [x - f * y for x, y in zip(comb_, bc)]
            piv = next((i for i, x in enumerate(vec) if x != 0), None)
            if piv is None:
                return comb_[: k + 1]
            basis.append((piv, vec, comb_))
            cur = self.mul(cur, a)
        raise AssertionError("no linear dependence found")

    def minpoly_int(self, a):
        return primitive_int(self.minpoly(a))

    def roots(self):
        if self._roots is None:
            self._roots = complex_roots(self.H)
        return self._roots

    def embed(self, a, root):
        r = 0j
        for c in reversed(a):
            r = r * root + (c.numerator / c.denominator)
        return r


# -------------------------------------------------------------------- Round 2: maximal orders and p-radicals


def _order_mult_table(K, W, Winv):
    n = K.n
    T = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            co = vec_mat(K.mul(W[i], W[j]), Winv)
            assert all(x.denominator == 1 for x in co), "lattice is not closed under multiplication"
            T[i][j] = T[j][i] = [int(x) for x in co]
    return T


def _radical_mod_p(T, n, p):
    """Basis (mod p) of the nilradical of O/pO, O given by its integral multiplication table T."""

    def mulm(x, y):
        res = [0] * n
        for i in range(n):
            xi = x[i]
            if xi:
                for j in range(n):
                    yj = y[j]
                    if yj:
                        t = xi * yj
                        Tij = T[i][j]
                        for l in range(n):
                            res[l] += t * Tij[l]
        return [v % p for v in res]

    def powm(x, e):
        result = None
        base = x
        while e:
            if e & 1:
                result = base if result is None else mulm(result, base)
            e >>= 1
            if e:
                base = mulm(base, base)
        return result

    F = [powm([int(i == j) for j in range(n)], p) for i in range(n)]
    Fk = [row[:] for row in F]
    q = p
    while q < n:
        Fk = [[sum(Fk[i][l] * F[l][j] for l in range(n)) % p for j in range(n)] for i in range(n)]
        q *= p
    FT = [[Fk[i][j] for i in range(n)] for j in range(n)]
    return nullspace_mod_p(FT, p)


def maximal_order(H, primes):
    """Round 2.  Returns (K, W, idx): the rows of W are a Z-basis (power-basis coordinates) of an order of
    K = Q[x]/(H) that is maximal at every p in primes; idx[p] = v_p of its index over Z[theta]."""
    K = NumberField(H)
    n = K.n
    W = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    idx = {}
    for p in primes:
        while True:
            Winv = mat_inv(W)
            T = _order_mult_table(K, W, Winv)
            rad = _radical_mod_p(T, n, p)
            J = hnf_rows([list(v) for v in rad] + [[p * int(i == j) for j in range(n)] for i in range(n)])
            assert len(J) == n
            Jinv = mat_inv(J)
            C = []
            for i in range(n):
                row = []
                for j in range(n):
                    y = [0] * n
                    for l in range(n):
                        cjl = J[j][l]
                        if cjl:
                            Til = T[i][l]
                            for t in range(n):
                                y[t] += cjl * Til[t]
                    z = vec_mat(y, Jinv)
                    assert all(x.denominator == 1 for x in z), "I_p is not an ideal"
                    row += [int(x) % p for x in z]
                C.append(row)
            CT = [[C[i][j] for i in range(n)] for j in range(n * n)]
            ker = nullspace_mod_p(CT, p)
            if not ker:
                break
            L = hnf_rows([list(v) for v in ker] + [[p * int(i == j) for j in range(n)] for i in range(n)])
            assert len(L) == n
            W = [[sum(Fr(L[i][l], p) * W[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
            idx[p] = idx.get(p, 0) + len(ker)
    return K, W, idx


def radical_dim(K, W, p):
    """dim_{F_p} of the nilradical of O/pO = sum over primes P | p of (e_P - 1) f_P (for O maximal at p)."""
    T = _order_mult_table(K, W, mat_inv(W))
    return len(_radical_mod_p(T, K.n, p))


def monicize(G):
    """For G = a0 x^n + ... primitive integer (index = degree), the monic H(y) = a0^(n-1) G(y / a0)."""
    G = [int(x) for x in G]
    n = len(G) - 1
    a0 = G[-1]
    return [G[i] * a0 ** (n - 1 - i) for i in range(n)] + [1]


class FieldData:
    """Number field generated by a root of a primitive irreducible integer polynomial G, with its maximal
    order computed by Round 2.  disc is the exact field discriminant when `certified` is True; otherwise it
    is the discriminant of an order (hence a multiple of the field discriminant: an upper bound in absolute
    value)."""

    def __init__(self, G):
        self.G = [int(x) for x in G]
        self.n = len(self.G) - 1
        self.a0 = self.G[-1]
        self.H = monicize(self.G)
        self.discG = pdisc_int(self.G)
        self.discH = pdisc_int(self.H)
        assert self.discH == self.a0 ** ((self.n - 1) * (self.n - 2)) * self.discG, "disc(H) identity fails"
        fac, complete = factorize(self.discH)
        self.primes = sorted(p for p, e in fac.items() if e >= 2 and is_probable_prime(p) and p < MR_LIMIT)
        unresolved = [p for p, e in fac.items() if not (is_probable_prime(p) and p < MR_LIMIT)]
        self.certified = complete and not unresolved
        self.K, self.W, self.idx = maximal_order(self.H, self.primes)
        ind2 = 1
        for p, e in self.idx.items():
            ind2 *= p ** (2 * e)
        assert self.discH % ind2 == 0
        self.disc = self.discH // ind2
        self.index = isqrt(ind2)
        self.dK = math.log(abs(self.disc)) / self.n  # log root discriminant

    def ramified_primes(self):
        f, complete = factorize(self.disc)
        return sorted(f), f, complete

    def alpha(self):
        """The root alpha of G as an element of K = Q(theta), theta = a0 * alpha."""
        return self.K.scale(Fr(1, self.a0), self.K.gen())


# ------------------------------------------------------------------------- Mahler measure (rigorous enclosure)


def graeffe_step(P):
    n = len(P) - 1
    E = P[0::2]
    O = P[1::2]
    res = [0] * (n + 1)
    for i, x in enumerate(E):
        if x:
            for j, y in enumerate(E):
                res[i + j] += x * y
    for i, x in enumerate(O):
        if x:
            for j, y in enumerate(O):
                res[i + j + 1] -= x * y
    if res[n] < 0:
        res = [-c for c in res]
    return res


def mahler_log_bounds(G, steps=10):
    """Rigorous [lo, hi] with lo <= log M(G) <= hi for a nonzero integer polynomial G (index = degree).
    After s Graeffe steps P has roots gamma^(2^s) and M(P) = M(G)^(2^s);  |c_i| <= C(n,i) M(P) and
    M(P) <= ||P||_2 (Landau)."""
    P = [int(x) for x in G]
    n = len(P) - 1
    for _ in range(steps):
        P = graeffe_step(P)
    hi = 0.5 * math.log(sum(c * c for c in P))
    lo = max(math.log(abs(c)) - math.log(comb(n, i)) for i, c in enumerate(P) if c != 0)
    s = 2.0 ** steps
    lo, hi = lo / s, hi / s
    guard = 1e-12 * (1.0 + abs(hi))
    return max(0.0, lo - guard), hi + guard


def height_bounds(G, steps=10):
    """Rigorous enclosure of the absolute logarithmic Weil height of a root of the primitive irreducible G."""
    lo, hi = mahler_log_bounds(G, steps)
    n = len(G) - 1
    return lo / n, hi / n


# ------------------------------------------------------------------------------------- complex roots


def complex_roots(G, max_iter=4000):
    """All complex roots of a squarefree integer/rational polynomial (Durand-Kerner + Newton), with an a
    posteriori check |P(z)| / |P'(z)| * n <= 1e-8 * max(1, |z|)  (a root lies within that distance)."""
    a = [complex(float(x)) for x in G]
    n = len(a) - 1
    if n == 1:
        return [-a[0] / a[1]]
    lead = a[-1]
    R = 1.0 + max(abs(x / lead) for x in a[:-1])
    z = [R * 0.6 * cmath.exp(2j * cmath.pi * (k + 0.37) / n) * (0.7 + 0.3 * (k + 1) / n) for k in range(n)]
    der = [i * a[i] for i in range(1, n + 1)]

    def ev(poly, x):
        r = 0j
        for c in reversed(poly):
            r = r * x + c
        return r

    for _ in range(max_iter):
        moved = 0.0
        for i in range(n):
            num = ev(a, z[i]) / lead
            den = 1 + 0j
            for j in range(n):
                if j != i:
                    den *= z[i] - z[j]
            if den == 0:
                z[i] += 1e-6 * (1 + abs(z[i]))
                moved = 1.0
                continue
            dz = num / den
            z[i] -= dz
            moved = max(moved, abs(dz) / (1.0 + abs(z[i])))
        if moved < 1e-15:
            break
    for i in range(n):
        for _ in range(6):
            d = ev(der, z[i])
            if d == 0:
                break
            z[i] -= ev(a, z[i]) / d
    for w in z:
        d = ev(der, w)
        assert d != 0
        err = n * abs(ev(a, w) / d)
        assert err <= 1e-8 * max(1.0, abs(w)), ("root not certified", G, w, err)
    return z


# ----------------------------------------------------------------------------------- archimedean escape rates


def escape_rate(c, d, z0=0j, max_iter=400):
    """G_c(z0) = lim d^-n log^+ |f^n(z0)|, f = z^d + c over C.
    Once |z_n| > 1e8 * R (R = max(1,|c|)^(1/d)), |log|z_{n+1}| - d log|z_n|| <= 2|c|/|z_n|^d <= 2e-16, so
    G(z0) = d^-n log|z_n| up to 1e-15.  If the orbit has not left that disk after max_iter steps then
    0 <= G(z0) <= d^-max_iter (log(1e8 R) + log 2), which is returned as 0."""
    c = complex(c)
    z = complex(z0)
    R = max(1.0, abs(c)) ** (1.0 / d)
    B = 1e8 * R
    for n in range(max_iter + 1):
        az = abs(z)
        if az > B:
            return math.log(az) / float(d) ** n
        z = z ** d + c
    return 0.0


def hcrit_unicritical(K, c_elem, d, minpoly_c=None):
    """h_crit(z^d + c) = hhat_f(0) for c in the number field K:
    finite part (1/d) * (1/n_c) log a0(c)   [sum over finite v of r_v log^+|c|_v = (1/n_c) log a0(c)]
    plus the mean over the embeddings of K of the archimedean escape rate of 0.
    Returns (h_crit, h(c) enclosure (lo, hi), n_c, a0(c), list of sigma(c))."""
    if minpoly_c is None:
        minpoly_c = K.minpoly_int(c_elem)
    n_c = len(minpoly_c) - 1
    a0c = abs(minpoly_c[-1])
    sig = [K.embed(c_elem, r) for r in K.roots()]
    arch = sum(escape_rate(s, d) for s in sig) / len(sig)
    fin = math.log(a0c) / (d * n_c)
    return fin + arch, height_bounds(minpoly_c), n_c, a0c, sig


# --------------------------------------------------------------------------------------------- self test


def self_test():
    """Validation of the toolkit against classical values.  Returns the number of assertions made."""
    cnt = 0
    # discriminants of polynomials
    assert pdisc_int([3, 2, 1]) == 2 * 2 - 4 * 3
    cnt += 1
    assert pdisc_int([-1, -1, 0, 1]) == -23
    cnt += 1
    assert pdisc_int([1, 0, 0, 0, 1]) == 256
    cnt += 1
    assert pdisc_int([-8, -2, -1, 1]) == -2012
    cnt += 1
    # factorisation
    f, ok = factorize(2 ** 4 * 3 ** 2 * 1000003 * 998244353)
    assert ok and f == {2: 4, 3: 2, 1000003: 1, 998244353: 1}
    cnt += 1
    f, ok = factorize((10 ** 9 + 7) ** 2 * (10 ** 9 + 9))
    assert ok and f == {10 ** 9 + 7: 2, 10 ** 9 + 9: 1}
    cnt += 1
    # field discriminants (classical tables)
    known = [
        ([-1, -1, 0, 1], -23),
        ([-2, 0, 0, 1], -108),
        ([1, -2, -1, 1], 49),
        ([-1, -3, 0, 1], 81),
        ([-8, -2, -1, 1], -503),
        ([-3, 0, 0, 1], -243),
        ([-6, 0, 0, 1], -972),
        ([-10, 0, 0, 1], -300),
        ([-19, 0, 0, 1], -1083),
        ([1, 0, 0, 0, 1], 256),
        ([-2, 0, 0, 0, 1], -2048),
        ([-1, -1, 0, 0, 1], -283),
        ([1, 0, -10, 0, 1], 2304),
        ([36, 0, -8, 0, 1], 400),
        ([1, 1, 1, 1, 1], 125),
        ([1, 0, -1, 0, 1], 144),
        ([1, 1, 1, 1, 1, 1, 1], -16807),
        ([1, 0, 0, 1, 0, 0, 1], -19683),
        ([-2, 0, 0, 0, 0, 1], 50000),
        ([-1, -1, 0, 0, 0, 1], 2869),
        ([1, 0, 0, 0, 0, 0, 0, 0, 1], 2 ** 24),
    ]
    for G, D in known:
        fd = FieldData(G)
        assert fd.certified and fd.disc == D, (G, fd.disc, D)
        cnt += 1
    # quadratic fields: disc Q(sqrt m) = m or 4m
    for m in range(-40, 41):
        if m in (0, 1):
            continue
        s, t = squarefree_part(m)
        if t != 1:
            continue
        fd = FieldData([-m, 0, 1])
        expect = m if m % 4 == 1 else 4 * m
        assert fd.disc == expect, (m, fd.disc, expect)
        cnt += 1
    # non-monic generators give the same field discriminant: 2x^2 - 1 (Q(sqrt 2)), 9x^3 - 2 (Q(cbrt 6))
    assert FieldData([-1, 0, 2]).disc == 8
    assert FieldData([-2, 0, 0, 9]).disc == -972
    cnt += 2
    # irreducibility certificates
    assert certify_irreducible([-1, -1, 0, 1]) is True
    assert certify_irreducible([-2, 0, 0, 0, 1]) is True
    assert certify_irreducible([1, 0, -10, 0, 1]) is None  # V4: never certified by patterns
    assert certify_irreducible([1, 0, 2, 0, 1]) is False  # (x^2+1)^2
    cnt += 4
    # Mahler measure: x^2 - x - 1 has M = golden ratio; cyclotomic has M = 1; 2x - 3 has M = 3
    lo, hi = mahler_log_bounds([-1, -1, 1], 14)
    phi = math.log((1 + 5 ** 0.5) / 2)
    assert lo <= phi <= hi and hi - lo < 2e-4, (lo, hi, phi)
    lo, hi = mahler_log_bounds([1, 1, 1, 1, 1], 14)
    assert lo <= 0.0 <= hi and hi < 2e-4
    lo, hi = mahler_log_bounds([-3, 2], 14)
    assert lo <= math.log(3) <= hi and hi - lo < 2e-4
    cnt += 3
    # minimal polynomial in a field: in Q(sqrt2 + sqrt3) the element theta^2 has minimal polynomial x^2 - 10x + 1
    K = NumberField([1, 0, -10, 0, 1])
    t2 = K.mul(K.gen(), K.gen())
    assert K.minpoly_int(t2) == [1, -10, 1]
    cnt += 1
    # escape rates: c = 0 -> 0; c = -2 (Chebyshev, d = 2) -> 0; c = 2, d = 2: G(0) > 0 and G(0) = G(c)/2
    assert escape_rate(0, 2) == 0.0 and escape_rate(-2, 2) < 1e-12
    g0 = escape_rate(2, 2)
    assert abs(g0 - escape_rate(2, 2, z0=2) / 2) < 1e-13 and g0 > 0.3
    cnt += 2
    return cnt


if __name__ == "__main__":
    print("ref1_nf self test: %d assertions passed" % self_test())
