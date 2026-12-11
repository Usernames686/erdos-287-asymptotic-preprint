# Referee Roadmap — An Effective Theorem for Erdős Problem 287 (v2.2.0)

This one-page guide highlights the highest-leverage verification points in the 64-page, 16-section self-contained manuscript `erdos287_effective_main.tex` (bilingual English Abstract and French Résumé, single-page Table of Contents, Section 1.1 heuristic overview, global parameter reference Table 1, complete 37-witness Pocklington chain Table 3, Remark 16.1 open research directions, and 16 verified references; combining the level-27/50 asymptotic framework in Part I with the Siegel-free effective threshold and 36-hop Pocklington lower extension in Part II).

## Part I — Asymptotic Level-27/50 Framework (Sections 2–8)

1. **Two-stage Rosser pruning and the $s=2$ boundary (§3.3, Lemma 3.3):** Check the fixed-$s$ hypotheses following (3.5), the first-failure identity, the two actual prime segments, the half-integer cutoff $D_* = \lfloor D \rfloor + \frac{1}{2}$, and the sequential limit $X \to \infty$ followed by $\varepsilon \downarrow 0$ (the classical dimension-one linear upper-sieve main term in Lichtman's formulation is invoked only at fixed $s > 2$, while the level-$27/50$ distribution estimate (3.7) is proved directly in Sections 4–7 via the dispersion method and the Weil–Estermann bound).
2. **Collision, centering, and common-divisor lifting ledger (§6.2–§6.4, Table 2, Lemmas 5.1–5.4):** Follow the five-layer accounting ledger in Table 2, checking each term's periodic mean, Möbius coprimality expansion on $RC, CR, CC$, the retained $H^{-2}$ before the square root in collision terms, the $2^{5J_2}$ five-axis multiplicity bound, the single actual lift bounded by the sum over all $s$ lifts, and the $\sum s^{-7/4}$ convergence.
3. **Self-contained rough large-sieve row variance (§6.3, Lemma 6.1, (6.8)):** Check the removal of only the principal character modulo $q$, conductor $> y$ reduction, the explicit primitive-character large-sieve Gram row-sum bound, induced-character Möbius expansion, and weighted Cauchy–Schwarz yielding the explicit $\sqrt{128}$ constant.

## Part II — Siegel-Free Effective Threshold & Lower Frontier (Sections 9–16)

4. **Compact `lcm`-CRT template & narrow-transition weight (§9, Props 9.1–9.2):** Keeping $(\theta, \sigma) = (27/50, 51/100000)$ unchanged from Part I while widening the simplex support from $\delta = 10^{-4}$ to $\delta = 1249/5000000$ within the same $\sigma$-budget, verify $\lg K < k^{43/4}/3$, $\lg N_0 < k^{43/4}/2$, the $h_{100}$ support/flatness transition on $[1,2]$, and $L_f = 29{,}169{,}951$.
5. **Fixed-base weighted Bombieri–Vinogradov endpoint theorem (§10–§11, Theorem 10.3 & Prop 11.1):** Check the single common exceptional conductor across all coordinates, the explicit small-conductor contour bound using elementary $L(1,\chi)$ bounds (zero Siegel theorem), the $1/\varphi(B)$ base normalization ($3400 V^2 (\log Z)^{7/2}/\varphi(B)$), and single-prime deletion.
6. **Uniform finite-window Rosser, Euler, power-saving budgets & 7 simultaneous bounds (§12–§15, Props 12.1–14.3, Lemma 15.1):** Check the uniform small-segment majorant $8\beta^{5/2}$, explicit Euler/overlap bounds ($48k$), five-axis Abel derivative bound ($<10^{26}<10^{200}$), and closure of all seven simultaneous inequalities at $V_{\mathrm{cut}} = 2^{k^{11}}$, $X_0 = 2^{V_{\mathrm{cut}}}$, $M_{\mathrm{eff}} = X_0^2 = 2^{2^{k^{11}+1}}$.
7. **Deterministic 36-hop Pocklington lower frontier (§16.1, Theorem 1.2 & Table 3):** Check all 37 witness primes $Q_0, \dots, Q_{36}$ printed in Table 3 and the continuous chain $P_j \le B_{j-1}+1$ excluding $[M_0, B_{36}]$ from $M_0 = 3001 q_{\mathrm{cert}} \approx 7.227 \times 10^{1009}$ to $B_{36} = \lfloor 2\mathrm{e} \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$. Within this standalone verification, $[2, M_0) \cup (B_{36}, M_{\mathrm{eff}})$ remains open.

## Reproducibility (Python 3 Standard Library, Zero Floating-Point Core)

```sh
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py
python3 -B verify_effective_main.py
```

## Independent Companion Paper

The classical level-$1/2$ double-exponential logarithmic density one and positive density preprint is archived separately as an independent paper with zero logical overlap:
- Zenodo DOI (v1.2.0): https://doi.org/10.5281/zenodo.25078099 (Concept DOI: https://doi.org/10.5281/zenodo.25003490)
