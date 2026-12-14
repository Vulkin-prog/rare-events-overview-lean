#!/usr/bin/env python3
"""Exact checks of the four-germ model and the binary square-product example.

These finite computations do not prove an asymptotic arithmetic estimate or
process limit. Only Python's standard library is used.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib, json

checks: Counter[str] = Counter()
def require(ok: bool, group: str) -> None:
    if not ok:
        raise AssertionError(group)
    checks[group] += 1

def factor(n: int) -> dict[int,int]:
    result: dict[int,int] = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p,0)+1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n,0)+1
    return result

def rank(rows: list[int]) -> int:
    rows = rows.copy()
    pivots: dict[int,int] = {}
    for row in rows:
        while row:
            col = row.bit_length()-1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    return len(pivots)

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('binary_and_germs.json'))
    args = parser.parse_args()
    # Four independent categorical germs, including all 4^4 configurations.
    k = 4; a = Q(1); c = Q(1,2); b = max(Q(0),a-abs(c))
    require(k > 2*(a+abs(c)), 'four_germs')
    categories = ((0,0,Q(5,8)), (1,0,Q(1,8)), (0,1,Q(1,8)), (1,1,Q(1,8)))
    law: dict[tuple[int,int],Q] = defaultdict(Q)
    configurations = 0
    for choices in product(categories, repeat=k):
        x = sum(v[0] for v in choices); y = sum(v[1] for v in choices)
        mass = Q(1)
        for v in choices: mass *= v[2]
        law[x,y] += mass
        configurations += 1
    require(configurations == 256, 'four_germs')
    require(sum(law.values()) == 1, 'four_germs')
    ex = sum(x*p for (x,y),p in law.items())
    ey = sum(y*p for (x,y),p in law.items())
    covariance = sum(x*y*p for (x,y),p in law.items())-ex*ey
    variance = sum((x+y)**2*p for (x,y),p in law.items())-(ex+ey)**2
    require(ex == ey == a, 'four_germs')
    require(covariance == b-a*a/k == Q(1,4), 'four_germs')
    require(variance == 2*a+2*b-4*a*a/k == 2, 'four_germs')
    require(law[0,0] == (1-(2*a-b)/k)**k == Q(625,4096), 'four_germs')
    require(2*a-b == Q(3,2) and 2*a == 2, 'early_void_exponents')
    require(b > 0, 'early_void_exponents')

    # Consecutive-product constraints and C's star encoding describe the same runs.
    values = list(range(99,103))+list(range(66,70))
    valuations = {n:factor(n) for n in values}
    primes = sorted({p for fac in valuations.values() for p in fac})
    vectors = {n:sum((fac.get(p,0)%2)<<j for j,p in enumerate(primes))
               for n,fac in valuations.items()}
    def consecutive(start: int) -> list[int]:
        return [vectors[start+j-1]^vectors[start+j] for j in range(3)]
    def star(start: int) -> list[int]:
        return [vectors[start-1]^vectors[start], vectors[start]^vectors[start+1],
                vectors[start]^vectors[start+2]]
    def event(rows: list[int], bits: int) -> bool:
        return all((row&bits).bit_count()%2 == rhs for row,rhs in zip(rows,(1,0,0)))
    first,second = consecutive(100),consecutive(67)
    require(rank(first) == rank(second) == 3,'binary_ranks')
    require(rank(first+second) == 5,'binary_ranks')
    require(rank(star(100)+star(67)) == 5,'binary_ranks')
    hits = Counter()
    for bits in range(1<<len(primes)):
        left,right = event(first,bits),event(second,bits)
        require(left == event(star(100),bits),'equivalent_run_encodings')
        require(right == event(star(67),bits),'equivalent_run_encodings')
        hits['left'] += left; hits['right'] += right; hits['both'] += left and right
    sample_size = 1<<len(primes)
    require(Q(hits['left'],sample_size) == Q(1,8),'binary_probabilities')
    require(Q(hits['right'],sample_size) == Q(1,8),'binary_probabilities')
    require(Q(hits['both'],sample_size) == Q(1,32),'binary_probabilities')
    require(99*102*66*68 == (99*68)*(102*66) == 6732**2,'square_product')
    # Every selected set of consecutive edges has an even boundary in each window.
    for mask in range(1<<3):
        boundary = 0
        for j in range(3):
            if mask & (1<<j): boundary ^= (1<<j) | (1<<(j+1))
        require(boundary.bit_count()%2 == 0,'even_boundary')
    # Substituting the critical scale into the cited profile: algebra, not proof of the bound.
    for exponent in (Q(3,2)+Q(1,6), Q(1)+Q(2,3), Q(2,3)+1):
        require(exponent == Q(5,3),'critical_exponent_algebra')
    require(Q(5,3)-2 == Q(-1,3),'critical_exponent_algebra')

    report = {'status':'PASS', 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'assertions':dict(checks),'total_assertions':sum(checks.values()),
              'four_germ_example':{'enumerated_configurations':configurations,
                    'mean_A':str(ex),'mean_B':str(ey),'covariance':str(covariance),
                    'variance_total':str(variance),'void_probability':str(law[0,0]),
                    'target_void_exponent':str(2*a-b)},
              'binary_example':{'values':values,'all_primes_including_even_valuations':primes,
                     'enumerated_sign_assignments':sample_size,'individual_ranks':[3,3],
                     'joint_rank':5,'joint_probability':'1/32','square_root':6732},
              'scope':'Exact finite examples and exponent algebra. Not a proof of a uniform asymptotic bound, a new theorem, or a rerun of reviewer code.'}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
