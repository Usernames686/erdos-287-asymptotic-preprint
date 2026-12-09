# Referee Roadmap — An Effective Theorem for Erdős Problem 287 (v2.1.0)

This one-page guide highlights the highest-leverage verification points in the polished 60-page, 16-section journal-ready manuscript `erdos287_effective_main.tex` (with bilingual English Abstract and French Résumé, single-page Table of Contents, 28 modular Lemma/Proposition/Proof units across Parts I and II, and 16 verified references; combining the level-27/50 asymptotic framework in Part I with the Siegel-free effective threshold and 36-hop Pocklington lower extension in Part II).

## Part I — Asymptotic Level-27/50 Framework (Sections 2–8)

1. **Two-stage Rosser pruning and the $s=2$ boundary (§3.3, Lemma 3.3):** Check the fixed-$s$ hypotheses following (3.5), the first-failure identity, the two actual prime segments, the half-integer cutoff $D_* = \lfloor D \rfloor + \frac{1}{2}$, and the sequential limit $X \to \infty$ followed by $\varepsilon \downarrow 0$ (Lichtman's linear-sieve main term is invoked only at fixed $s > 2$).
2. **Collision, centering, and common-divisor lifting ledger (§6.2–§6.4, (6.4)–(6.9), (5.2)):** Follow the six-step accounting ledger in order, checking each term's periodic mean, Möbius coprimality expansion on $RC, CR, CC$, the retained $H^{-2}$ before the square root in collision terms, the $2^{5J_2}$ five-axis multiplicity bound, the single actual lift bounded by the sum over all $s$ lifts, and the $\sum s^{-7/4}$ convergence.
3. **Self-contained rough large-sieve row variance (§6.3, Lemma 6.1, (6.7)–(6.8)):** Check the removal of only the principal character modulo $q$, conductor $> y$ reduction, the primitive-character large-sieve Gram row-sum bound, induced-character Möbius expansion, and weighted Cauchy–Schwarz.

## Part II — Siegel-Free Effective Threshold & Lower Frontier (Sections 9–16)

4. **Compact `lcm`-CRT template & narrow-transition weight (§9):** Verify $\lg K < k^{43/4}/3$, $\lg N_0 < k^{43/4}/2$, the $h_{100}$ support/flatness transition on $[1,2]$, and $L_f = 29{,}169{,}951$.
5. **Fixed-base weighted Bombieri–Vinogradov endpoint theorem (§10–§11, Theorem 10.1):** Check the single common exceptional conductor across all coordinates, the explicit small-conductor contour bound using elementary $L(1,\chi)$ bounds (zero Siegel theorem), the $1/\varphi(B_i)$ base normalization ($3400 V^2 (\log Z)^{7/2}/\varphi(B)$), and single-prime deletion.
6. **Uniform finite-window Rosser, Euler, power-saving budgets & 7 simultaneous bounds (§12–§15):** Check the closure of all seven simultaneous inequalities at $V_0 = 2^{k^{11}}$, $X_0 = 2^{V_0}$, $M_{\mathrm{eff}} = X_0^2 = 2^{2^{k^{11}+1}}$.
7. **Deterministic 36-hop Pocklington lower frontier (§16.1, Theorem 1.2):** Check the continuous chain $P_j \le B_{j-1}+1$ from $M_0 = 3001 q_{\mathrm{cert}}$ to $B_{36} = \lfloor 2e \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$.

## Reproducibility (Python 3 Standard Library, Zero Floating-Point Core)

```sh
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py
python3 -B verify_unconditional_seam_3logM.py
python3 -B verify_effective_main.py
```

## Independent Companion Paper

The classical level-$1/2$ double-exponential logarithmic density one and positive density preprint is archived separately as an independent paper with zero logical overlap:
- Zenodo DOI: https://doi.org/10.5281/zenodo.25017540 (Concept DOI: https://doi.org/10.5281/zenodo.25003490)
