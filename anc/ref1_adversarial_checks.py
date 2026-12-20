#!/usr/bin/env python3
"""ref1_adversarial_checks.py -- independent adversarial verification for the referee audit of
Theorems V, V' and W of reports/m2_morton_silverman_fable_report.md.

Run:   python3 -I ref1_adversarial_checks.py            (all sections; a few minutes)
       python3 -I ref1_adversarial_checks.py 4 6        (selected sections)

Standard library only.  Integers, rationals, field discriminants, valuations and all algebraic identities
are exact.  Floating point enters only through logarithms and archimedean escape rates, always with an
explicit guard.  Failures are collected and listed; the exit status is non-zero if any check fails.
The full transcript is also written to ref1_adversarial_checks_output.txt next to this file.

Sections
  0  toolkit validation (Round 2 discriminants against classical tables, local fields)
  1  Lemma 3.7      d_K <= log n + n(n-1) h(gamma)
  2  Lemma 3.8(a)   d_{Q(c,T)} <= Lambda h_crit + C_3, and every intermediate claim of its proof
  3  Lemma 3.1      rad_F - rad_K <= d_K - d_F, local form at tame and wild primes
  4  Lemma 3.9      exact censuses of the K_v-rational tower E_m (unramified, ramified, p < d, wild p | d)
  5  Proposition 2.3 (Moebius determinant, Pluecker identity, choice of m_j, count of bad vectors)
  6  every algebraic / constant inequality in Steps 0-6 of Theorem V, in Theorem V' and in Theorem W
  7  the referee's lemmas A-D (self-contained replacements for Looper's Props 4.1, 5.1 and Thm 4.3 in the
     unicritical case) and the local accounting of Step 5 on rational preperiodic points
"""
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import ref1_nf as nf  # noqa: E402
import ref1_local as loc  # noqa: E402
from ref1_util import LOG  # noqa: E402


def main(argv):
    want = set(int(a) for a in argv) if argv else set(range(8))
    t0 = time.time()
    LOG.P("ref1_adversarial_checks.py -- python %s" % sys.version.split()[0])
    LOG.P("sections requested: %s" % sorted(want))
    rng = random.Random(20261216)
    pool = []
    timings = []

    def run(k, fn):
        if k in want:
            t = time.time()
            n0 = LOG.nchecks
            fn()
            timings.append((k, time.time() - t, LOG.nchecks - n0))

    def sec0():
        LOG.P("")
        LOG.P("=" * 100)
        LOG.P("SECTION 0.  Toolkit validation")
        a = nf.self_test()
        b = loc.self_test()
        LOG.nchecks += a + b
        LOG.P("   number-field toolkit: %d assertions (Round 2 field discriminants of 21 classical fields and of all" % a)
        LOG.P("   quadratic fields Q(sqrt m), |m| <= 40; factorisation; irreducibility certificates; Mahler enclosures)")
        LOG.P("   local-field toolkit: %d assertions (ord is multiplicative and ultrametric in 7 fields; local heights)" % b)

    run(0, sec0)
    if want & {1, 2, 3}:
        import ref1_sec_fields as sf

        run(1, lambda: sf.section1(rng, pool))
        run(2, lambda: sf.section2(rng))
        if 3 in want and not pool:
            sf.section1(random.Random(7), pool)
        run(3, lambda: sf.section3(rng, pool))
    if want & {4}:
        import ref1_sec_trees as stt

        run(4, lambda: stt.section4(rng))
    if want & {5, 6, 7}:
        import ref1_sec_algebra as sa

        run(5, lambda: sa.section5(rng))
        run(6, lambda: sa.section6(rng))
        run(7, lambda: sa.section7(rng))
    LOG.P("")
    LOG.P("=" * 100)
    LOG.P("SUMMARY")
    for k, dt, nc in timings:
        LOG.P("   section %d: %7d checks, %6.1f s" % (k, nc, dt))
    LOG.P("   total checks: %d     failures: %d     wall time: %.1f s" % (LOG.nchecks, len(LOG.failures), time.time() - t0))
    if LOG.failures:
        LOG.P("   FAILED CHECKS:")
        for m in LOG.failures[:50]:
            LOG.P("     - " + m)
    else:
        LOG.P("   ALL CHECKS PASSED")
    if not argv:
        with open(os.path.join(HERE, "ref1_adversarial_checks_output.txt"), "w") as fh:
            fh.write("\n".join(LOG.lines) + "\n")
    return 1 if LOG.failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
