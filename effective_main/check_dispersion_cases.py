#!/usr/bin/env python3
"""Exact small cases for Sections 3, 6 and 7. No analytic estimate is tested."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, lcm


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def conductor():
    cases = 0
    for exceptional in (1, 3, 8, 12, 15, 21):
        def allowed(d):
            return exceptional == 1 or d % exceptional != 0
        for base, n in product(range(1, 37), range(1, 41)):
            if gcd(base, n) != 1:
                continue
            modulus = base*n
            divisors = [d for d in range(2, modulus+1) if modulus % d == 0]
            require(allowed(modulus) == (exceptional not in divisors), "induced conductor")
            if exceptional == 1:
                require(allowed(modulus), "vacuous case")
            elif gcd(modulus, exceptional) == 1:
                require(allowed(modulus), "prime deletion")
            cases += 1
    return cases


@lru_cache(None)
def fourier_prefix(j, limit, S, k):
    """Use exact root-of-unity orthogonality, including incomplete prefixes."""
    P = 2*S+1
    tally = 0
    for t in range(S, min(2*S, limit//j)+1):
        # Sum exp(2 pi i l(k-t)/P) over l mod P, collected by residue.
        residues = Counter(l*(k-t) % P for l in range(P))
        d = gcd(k-t, P)
        require(residues == Counter({r:d for r in range(0, P, d)}), "Fourier orbit")
        if d == P:
            tally += 1
    require(tally == int(j*k <= limit), "product prefix")
    return tally


def check_rows():
    H, B, v, Q, R, S, N = 3, 2, 5, 7, 11, 7, 480
    eta, c = 2, -5
    # Examples have positive rough prime axes, each in its stated dyadic box.
    qs, js, ks = (7,11,13), (11,13,17,19), (7,11,13)
    counts = Counter()
    grouped = defaultdict(set)
    arrays = {}
    for q,j,j2,k2 in product(qs, js, js, ks):
        u, w2 = H*q, j2*k2
        if gcd(q,j) != 1 or gcd(q*j,w2) != 1 or gcd(j2,k2) != 1:
            continue
        for n1 in range(N+1, 2*N, 2):
            for diff in (-5*B*u,-2*B*u,-B*u,B*u,2*B*u,5*B*u):
                n2 = n1-diff
                if not N <= n2 <= 2*N or gcd(n1,B*u*j)>1 or gcd(n2,B*u*w2)>1:
                    continue
                s = gcd(n1,n2)
                r1,r2 = n1//s,n2//s
                b,t = r2*j,r1*w2
                f,rem = divmod(r1-r2,u)
                require(not rem and 0 < abs(f)*s*H*Q <= 4*N, "f range")
                require(gcd(b,t)==1 and s*t == n1*w2, "outer coprimality")
                require(N*R <= s*b <= 4*N*R and N*R*S <= s*t <= 8*N*R*S, "box")
                omega = (eta-c)*pow(n1*q*j*w2,-1,H) % H
                lifts = [c*f*pow(b,-1,t) % t+i*t for i in range(s)]
                actual = [z for z in lifts if (u*j*z+c) % n1 == 0]
                require(len(actual)==1, "lift uniqueness")
                Z = actual[0]
                require(len(set(lifts))==s and Z in lifts, "actual in all lifts")
                grouped[(s,omega)].add((b,t,f))
                require(omega != 0, "nontrivial color")
                counts["outer"] += 1
                counts["shared s"] += s>1
                counts["s divides c"] += s>1 and c%s==0
                for k in ks:
                    allowed = gcd(k,n1)==gcd(k,w2)==gcd(k,c)==gcd(k,B*H*v)==1
                    inner = gcd(k,c*s*t)==1 and gcd(k,B*H*v)==1
                    require(allowed == inner, "inner domain")
                    if not inner:
                        counts["removed unit"] += 1
                        continue
                    first,second = q*j*k, q*w2
                    period = H*lcm(first,second)
                    require(period==u*j*k*w2, "CRT period")
                    # Enumerate all roots over the period by walking the first class.
                    roots = [a for a in range(c*pow(n1,-1,first) % first,period,first)
                             if (a*n2-c) % second==0 and (a*n1-eta) % H==0
                             and (a*n2-eta) % H==0]
                    require(len(roots)==1, "periodic density")
                    mode = "k with q" if k==q else "k with j" if k==j else "unrelaxed"
                    counts[mode] += 1
                    if k==q or k==j:
                        step = H*q*(k if k==q else k*k)
                        require((H*first)%step==0, "same-side step")
                        Y = H*first
                        hit = sum(1 for m in range(roots[0]%step,3*Y+1,step)
                                  if Y <= m <= 3*Y)
                        require(hit*step <= 4*Y, "progression count")
                    for limit in (76, 120, 143, 220, 288):
                        enabled = fourier_prefix(j,limit,S,k)
                        counts["cutoff hit" if enabled else "cutoff miss"] += 1
                    for h in (-3, 1, 2):
                        lhs = F(h*roots[0],period)
                        smooth = F(h*c,n1*period)
                        color = F(h*omega*pow(k,-1,H),H)
                        lift = F(h*Z*pow(k,-1,s*t),s*t)
                        require((lhs-smooth-color-lift).denominator==1, "phase")
                        require(F(1,period)==F(1,u*j*S*w2)*F(S,k), "weight")
                        # One normalized axis coefficient, two signs and two Fourier modes.
                        for ell in (0,4):
                            key = s,omega,h,k,ell
                            gamma = F(S,k)*(-1)**ks.index(k), (color+F(ell*k,2*S+1)) % 1
                            require(gamma==arrays.setdefault(key,gamma), "fixed array")
                        counts["phases"] += 1
    for name in ("unrelaxed","k with q","k with j","shared s","s divides c",
                 "cutoff hit","cutoff miss","removed unit","phases"):
        require(counts[name]>0, "empty case "+name)
    counts["multi-triple groups"] = sum(len(a)>1 for a in grouped.values())
    require(counts["multi-triple groups"]>1, "grouping")
    return counts


if __name__=="__main__":
    print("Conductor/base pairs", conductor())
    for label,count in sorted(check_rows().items()):
        print(label, count)
    print("PASS. Finite identities and examples only. No claim of a uniform 27/50 bound.")

