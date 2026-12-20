#!/usr/bin/env python3
"""ref1_util.py -- logging and assertion bookkeeping shared by the referee check modules."""


class Log:
    def __init__(self):
        self.lines = []
        self.nchecks = 0
        self.failures = []

    def P(self, *a):
        s = " ".join(str(x) for x in a)
        print(s, flush=True)
        self.lines.append(s)

    def check(self, cond, msg=""):
        """Record one assertion.  Failures are collected (and printed) rather than raised, so that a single
        run reports every failing claim; the driver exits non-zero if any failure was recorded."""
        self.nchecks += 1
        if not cond:
            self.failures.append(str(msg))
            self.P("   *** FAIL: " + str(msg))
        return bool(cond)


LOG = Log()
