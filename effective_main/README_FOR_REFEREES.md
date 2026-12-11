# Referee Roadmap — An Effective Theorem for Erdős Problem 287 (v2.3.0)

This one-page guide highlights the highest-leverage verification points in the unified **48-page, 10-section** self-contained manuscript `erdos287_effective_main.tex` (English Abstract with explicit open-range scope statement, single-page Table of Contents, Section 1 overview and verbatim AI-assistance disclosure, global parameter reference Table 1, itemized nine-factor counting budget Table 2, complete 37-witness Pocklington chain Table 4, Remark 10.2 open research directions, and 15 verified references).

Unlike earlier two-part drafts, Version 2.3 merges the entire level-$27/50$ analytic engine and the Siegel-free effective bounds into **one linear, single-parameter-track proof** ($\delta = 1249/5000000$, $L_f = 29{,}169{,}951$, $k = 26 \cdot 2^{L_f}$) with **zero forward logical dependencies**: the master scale envelope (Lemma 2.5) is established upfront in Section 2.4 before Sections 3–9 invoke it.

## Seven Priority Verification Points (Linear Order)

1. **Distance graph, compact `lcm`-CRT template, test function, and master scale envelope (§2, Props 2.2–2.3, Lemma 2.5):** Check the 26-class distance graph ($\alpha = 7$), $\lg K < k^{43/4}/3$, $\lg Q_{\rm class} < k^{43/4}/2$, the narrow-transition $h_{100}$ weight on $[1,2]$ with $L_f = 29{,}169{,}951$, and all seven scale-envelope groups in Lemma 2.5 at $V_{\rm cut} = 2^{k^{11}}$, $X_0 = 2^{V_{\rm cut}}$, $M_{\mathrm{eff}} = X_0^2 = 2^{2^{k^{11}+1}}$.
2. **Fixed-base Siegel-free Bombieri–Vinogradov endpoint bound and single-prime deletion (§3, Theorem 3.3 & Prop 3.4):** Check the single common exceptional conductor across all coordinates, the explicit small-conductor contour bound using elementary $L(1,\chi)$ bounds (zero Siegel theorem), the $1/\varphi(B)$ base normalization ($3400 V^2 (\log X_{\rm max})^{7/2}/\varphi(B)$), and single-prime exceptional-conductor deletion.
3. **Maynard–Tao moments, Euler products, and two-stage Rosser pruning (§4, Lemma 4.2, Prop 4.3, Prop 4.4):** Check the upfront justification of Lichtman's classical fixed-$s$ linear upper-sieve main term (Lemma 4.2 exact first-failure identity and prime-deletion monotonicity; level-$27/50$ distribution is proved directly in §§5–8, not imported from Lichtman), the explicit Euler/overlap bound ($48k$), and the uniform small-segment majorant $8\beta^{5/2}$.
4. **Mixed residue classes, three-box Rosser factorization, and itemized counting budgets (§5, Lemma 5.1, Table 2):** Check the three-box decomposition and the nine itemized finite counting factors in Table 2 (Heath–Brown, sharp cutoff, $M_{\rm sep}$, $D_J^{20}$, rough markings, root+Cauchy, row variance, lifting+Abel, no-medium slicing), all independently verified in `verify_effective_main.py`.
5. **Common-divisor lifting and sharp-interval Weil–Estermann completion (§6, Lemmas 6.1–6.5):** Check the periodic means, Möbius coprimality expansions on $RC, CR, CC$, the single actual lift bounded by the sum over all $s$ lifts, and the $\sum s^{-7/4}$ convergence.
6. **Self-contained rough large-sieve row variance, five-axis Abel summation, and hyperbola slicing (§7–§8, Lemma 7.1, Prop 7.3, Prop 8.1):** Check the removal of only the principal character modulo $q$, conductor $> y$ reduction, explicit primitive-character large-sieve Gram bound ($\sqrt{128}$), five-axis Abel derivative bound ($<10^{26}<10^{200}$), and no-medium-axis hyperbola slicing.
7. **Assembly, 26-class occupancy, and 36-hop Pocklington lower frontier (§9–§10, Theorem 1.2 & Table 4):** Check the 26-class occupancy assembly (§9) and all **37 rows** ($j = 0, \dots, 36$) of exact witness primes $Q_j$ and continuous chain endpoints $B_j$ printed verbatim in Table 4, unconditionally excluding $[M_0, B_{36}]$ from $M_0 = 3001 q_{\mathrm{cert}} \approx 7.227 \times 10^{1009}$ to $B_{36} = \lfloor 2\mathrm{e} \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$. Within this standalone verification, $[2, M_0) \cup (B_{36}, M_{\mathrm{eff}})$ remains open.

## Reproducibility (Python 3 Standard Library, Zero Floating-Point Core)

```sh
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py
python3 -B verify_effective_main.py
```

## Independent Companion Paper (Recommended First Read)

The shorter, completely independent classical level-$1/2$ double-exponential logarithmic density one and positive density preprint is archived separately with zero logical overlap:
- Zenodo DOI (v1.3.0): https://doi.org/10.5281/zenodo.25079899 (Concept DOI: https://doi.org/10.5281/zenodo.25003490)
- aiXiv: https://aixiv.online/abs/2612.03514
