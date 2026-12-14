#!/usr/bin/env python3
"""Finite checks for the worked examples in the expository article.

Exact arithmetic uses fractions.Fraction. The explicitly labelled Decimal checks
are numerical diagnostics, not interval certificates. No asymptotic theorem of
the four research papers is tested or certified by this program.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
import hashlib
import json
import sys

checks: Counter[str] = Counter()

def check(ok: bool, group: str, detail: object = '') -> None:
    if not ok:
        raise AssertionError(f'{group}: {detail}')
    checks[group] += 1


def joint_source(k: int, a: Q, b: Q) -> dict[tuple[int, int], Q]:
    categories = {(0, 0): 1-(2*a-b)/k, (1, 0): (a-b)/k,
                  (0, 1): (a-b)/k, (1, 1): b/k}
    out = {(0, 0): Q(1)}
    for _ in range(k):
        new: dict[tuple[int,int], Q] = defaultdict(Q)
        for (x, y), mass in out.items():
            for (u, v), prob in categories.items():
                if prob:
                    new[x+u, y+v] += mass*prob
        out = dict(new)
    return out


def decimal(x: Q) -> Decimal:
    return Decimal(x.numerator)/Decimal(x.denominator)


def poisson_pair_mass(x: int, y: int, a: Q, b: Q) -> Decimal:
    """Mass of (P10+P11,P01+P11), evaluated at 75 decimal digits."""
    aa, bb = decimal(a-b), decimal(b)
    total = Decimal(0)
    for d in range(min(x,y)+1):
        left = aa**(x+y-2*d) if x+y-2*d else Decimal(1)
        right = bb**d if d else Decimal(1)
        total += left*right/Decimal(factorial(x-d)*factorial(y-d)*factorial(d))
    return (-(decimal(2*a-b))).exp()*total


def interval_and_count_checks() -> list[dict[str, object]]:
    # Conditions are chosen to fit the exact unwrapped angular chart in the text.
    parameters = []
    for a in (Q(1,4), Q(1,2), Q(1), Q(3,2)):
        for ratio in (Q(-2), Q(-1), Q(-1,2), Q(0), Q(1,3), Q(1,2), Q(1), Q(2)):
            c = a*ratio
            b = max(Q(0), a-abs(c))
            k0 = (2*(a+abs(c))).numerator//(2*(a+abs(c))).denominator + 1
            for k in (k0, k0+2):
                check(k > 2*(a+abs(c)), 'rational_intervals')
                j1 = (-a/(2*k), a/(2*k))
                j2 = (-c/k-a/(2*k), -c/k+a/(2*k))
                overlap = max(Q(0), min(j1[1],j2[1])-max(j1[0],j2[0]))
                check(overlap == b/k, 'rational_intervals', (a,c,k))
                check(min(j1[0],j2[0]) > Q(-1,2) and max(j1[1],j2[1]) < Q(1,2), 'rational_intervals')
                probs = (1-(2*a-b)/k,(a-b)/k,(a-b)/k,b/k)
                check(sum(probs)==1 and min(probs)>=0, 'category_law')
                check(probs[1]+probs[3] == a/k and probs[2]+probs[3]==a/k, 'category_law')
                # Geometry, with exact rational positions.
                positions = [Q(1,4)+Q(2*i-1,24*k) for i in range(1,k+1)]
                check(len(set(positions))==k,'positions')
                for x in positions:
                    check(Q(1,4)<x<Q(1,3),'positions')
                    check(Q(1,2)<2*x<Q(2,3),'positions')
                    check(Q(3,4)<3*x<1,'positions')
                # Exact independent-germ convolution, not a Monte Carlo check.
                law = joint_source(k,a,b)
                check(sum(law.values())==1,'finite_joint_distribution')
                for r in range(k+1):
                    binom = Q(comb(k,r))*(a/k)**r*(1-a/k)**(k-r)
                    check(sum(v for (x,y),v in law.items() if x==r)==binom,'finite_joint_distribution')
                    check(sum(v for (x,y),v in law.items() if y==r)==binom,'finite_joint_distribution')
                mx=sum(x*v for (x,y),v in law.items());my=sum(y*v for (x,y),v in law.items())
                cov=sum(x*y*v for (x,y),v in law.items())-mx*my
                mean=sum((x+y)*v for (x,y),v in law.items())
                var=sum((x+y)**2*v for (x,y),v in law.items())-mean**2
                check(mx==my==a, 'finite_moments')
                check(cov==b-a*a/k,'finite_moments')
                check(mean==2*a and var==2*a+2*b-4*a*a/k,'finite_moments')
                check(law[0,0]==(1-(2*a-b)/k)**k, 'finite_void')
                # Anchor + independent filling gives the exact target intensities.
                check((a-b)+b==a and (a-b)+b==a, 'anchor_intensities')
                check((2*a)-(2*a-b)==b, 'anchor_intensities')
                parameters.append((k,a,b,law))
    numerical=[]
    with localcontext() as ctx:
        ctx.prec=75
        for q in (Q(0),Q(1,100),Q(1,10),Q(1,2),Q(1)):
            dq=decimal(q);e=(-dq).exp()
            check(1-dq<=e+Decimal('1e-70'),'decimal_bernoulli')
            # Sum of positive mass differences: the only surplus is at 1.
            exact_tv=dq*(1-e)
            check(exact_tv <= dq*dq+Decimal('1e-70'),'decimal_bernoulli')
        # For each source support, summing positive excesses gives the full TV;
        # outside it the source mass is zero, so no numerical tail truncation.
        for k,a,b,law in parameters[::8]:
            tv=sum(max(Decimal(0),decimal(mass)-poisson_pair_mass(x,y,a,b))
                   for (x,y),mass in law.items())
            bound=decimal((2*a-b)**2/k)
            check(tv <= bound+Decimal('1e-65'),'decimal_joint_tv')
            numerical.append({'k':k,'a':str(a),'b':str(b),'tv':str(tv),'upper_bound':str(bound)})
    return numerical


def shared_rotation_checks() -> None:
    # Exact finite cyclic analogue of translation invariance; continuous proof
    # is in the manuscript, and is not inferred from this finite analogue.
    for modulus in (11,17,23):
        target=set(range(3)); shift=2
        baseline=Counter(((u in target),((u+shift)%modulus in target)) for u in range(modulus))
        for h in range(modulus):
            hist=Counter((((u+h)%modulus in target),((u+h+shift)%modulus in target))
                         for u in range(modulus))
            check(hist==baseline,'finite_rotation_analogue')
            for types in product(baseline,repeat=2):
                check(hist[types[0]]*hist[types[1]]==baseline[types[0]]*baseline[types[1]],
                      'finite_rotation_analogue')


def forcing_checks() -> None:
    # Full joint law (environment, forced bits, untouched auxiliary coordinate).
    for r in range(1,5):
        size=2**r
        shift=lambda v: (v*v+3*v+1)%size
        prior={}
        for v,u,z in product(range(4),range(size),range(2)):
            prior[v,u,z]=Q(v+1,10)*Q(1,size)*Q(z+1,3)
        for target in range(size):
            conditional={s:p*size for s,p in prior.items() if s[1]^shift(s[0])==target}
            forced: dict[tuple[int,int,int],Q]=defaultdict(Q)
            for (v,u,z),mass in prior.items():
                forced[v,target^shift(v),z]+=mass
            check(dict(forced)==conditional,'binary_forcing_joint_law',(r,target))
            for state in forced:
                check(forced[state]==conditional[state],'binary_forcing_atoms')


def factor(n: int) -> dict[int,int]:
    out={}; p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1;n//=p
        p+=1
    if n>1:out[n]=out.get(n,0)+1
    return out


def gf2_rank(rows: list[int]) -> int:
    basis={}
    for row in rows:
        while row:
            lead=row.bit_length()-1
            if lead in basis:row^=basis[lead]
            else:basis[lead]=row;break
    return len(basis)


def square_relation_checks() -> None:
    values=list(range(99,103))+list(range(66,70))
    facs={n:factor(n) for n in values}
    primes=sorted({p for f in facs.values() for p in f})
    vectors={n:sum((e%2)<<primes.index(p) for p,e in facs[n].items()) for n in values}
    def rows(x: int) -> list[int]:
        return [vectors[x-1]^vectors[x],vectors[x]^vectors[x+1],vectors[x]^vectors[x+2]]
    r1,r2=rows(100),rows(67)
    check(gf2_rank(r1)==gf2_rank(r2)==3,'square_relation')
    check(gf2_rank(r1+r2)==5,'square_relation')
    check(99*66*102*68==6732**2,'square_relation')
    hit1=hit2=both=0
    for bits in range(1<<len(primes)):
        b1=all(((row&bits).bit_count()%2)==right for row,right in zip(r1,[1,0,0]))
        b2=all(((row&bits).bit_count()%2)==right for row,right in zip(r2,[1,0,0]))
        hit1+=b1;hit2+=b2;both+=b1 and b2
    check(Q(hit1,1<<len(primes))==Q(1,8),'square_relation')
    check(Q(hit2,1<<len(primes))==Q(1,8),'square_relation')
    check(Q(both,1<<len(primes))==Q(1,32),'square_relation')


def conventions_and_record_checks() -> None:
    for M in (16,32,64,100):
        for L in range(1,9):
            n=M-L
            starts=list(range(2,M-L+2))
            check([x-1 for x in starts]==list(range(1,n+1)), 'start_coordinates')
            for emax in range(7):
                mass=sum((Q(1,2**(e+2)) for e in range(emax+1) for sign in (-1,1)),Q(0))
                check(mass+Q(1,2**(emax+1))==1,'signed_geometric_marks')
                check(n*Q(1,2**L)*mass == sum(n*Q(1,2**(L+e+2))
                      for e in range(emax+1) for sign in (-1,1)), 'signed_geometric_marks')
    lengths=[4,2,7,7,11]; signs=[1,-1,1,-1,1]
    word=[];starts=[]
    for length,sign in zip(lengths,signs):
        starts.append(len(word)+1);word.extend([sign]*length)
    previous=0;recognitions=[]
    for start,length in zip(starts,lengths):
        if length>previous:
            recognitions.append(start+previous);previous=length
    check(recognitions==[1,11,28],'record_recognition')
    check(recognitions[-1]-starts[-1]+1==8,'record_recognition')
    visible=[];holders=[]
    for m in range(1,len(word)+1):
        candidates=[max(0,min(l,m-s+1)) for l,s in zip(lengths,starts)]
        best=max(candidates);first=candidates.index(best)
        visible.append(best);holders.append(first)
    check([visible[t-1] for t in range(28,32)]==[8,9,10,11],'record_recognition')
    check(holders[19]==2,'record_recognition')  # at prefix 20 the second length-7 run ties
    for T in (2,4,8,16):
        weights=[Q(2**(j+1)-2**j,2**T-1) for j in range(T)]
        check(sum(weights)==1,'clock_weights')
        check(weights[-1]==Q(2**(T-1),2**T-1),'clock_weights')
        check(Q(1,T)!=weights[-1],'clock_weights')


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path('elementary_diagnostics.json'))
    args=parser.parse_args()
    numerical=interval_and_count_checks()
    shared_rotation_checks();forcing_checks();square_relation_checks();conventions_and_record_checks()
    report={'status':'PASS','python':sys.version.split()[0],
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'assertions':dict(checks),'total_assertions':sum(checks.values()),
            'numeric_tv_examples':numerical,
            'scope':'Finite exact identities and separately labelled Decimal diagnostics; no asymptotic theorem or external proof is certified.'}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':'PASS','total_assertions':sum(checks.values()),'groups':dict(checks)},indent=2))

if __name__=='__main__':main()
