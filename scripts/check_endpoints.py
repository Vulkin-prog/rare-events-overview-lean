#!/usr/bin/env python3
"""Exact tests by cutting at actual endpoints on the circle, including the seam."""
from collections import Counter
from fractions import Fraction as Q
import json


def law(k, a, c, h):
    radius = a / (2 * k)
    shift = c / k
    cuts = {Q(0), Q(1)}
    for center in (-h, -h - shift):
        for endpoint in (center - radius, center + radius):
            cuts.add(endpoint % 1)
    def hit(t):
        return min(t % 1, (-t) % 1) < radius
    ordered = sorted(cuts)
    weights = Counter()
    for lo, hi in zip(ordered, ordered[1:]):
        x = (lo + hi) / 2 + h
        weights[hit(x), hit(x + shift)] += hi - lo
    return weights


def table(k, a, c):
    b = max(a - abs(c), 0)
    return Counter({(0, 0): 1 - (2 * a - b) / k, (1, 0): (a - b) / k,
                    (0, 1): (a - b) / k, (1, 1): b / k})


def checks():
    stats = Counter()
    for k in range(1, 9):
        for r in range(1, 17):
            a = Q(k * r, 16)
            for s in range(-16, 17):
                c = Q(k * s, 16)
                if a + abs(c) > k:
                    continue
                stats['parameter_triples'] += 1
                stats['at_equality'] += a + abs(c) == k
                stats['saturated_activation'] += table(k, a, c)[0, 0] == 0
                for h in (Q(0), Q(1, 2), Q(5, 7), Q(-7, 11)):
                    if law(k, a, c, h) != table(k, a, c):
                        raise AssertionError((k, a, c, h))
                    stats['circle_tables'] += 1
    # Beyond the sufficient range a wrap can create overlap at the other end.
    actual = law(1, Q(3, 5), Q(3, 5), Q(0))[1, 1]
    claimed = table(1, Q(3, 5), Q(3, 5))[1, 1]
    if (actual, claimed) != (Q(1, 5), 0):
        raise AssertionError("incorrect outside-range test")
    return {"exact_checks": dict(stats), "outside_range": {
        "k": 1, "a": "3/5", "c": "3/5",
        "circular_overlap": str(actual), "unwrapped_prediction": str(claimed)}}


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2))
