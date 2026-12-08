# An Asymptotic Theorem for Erdős Problem 287 (Preprint Seeking Independent Verification)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24973324.svg)](https://doi.org/10.5281/zenodo.24973324)

**Author:** Wankang Chen (`aaa12345678abcw@qq.com`)  
**Zenodo Permanent Record (v1.0.0):** <https://doi.org/10.5281/zenodo.24973324> (all versions: <https://doi.org/10.5281/zenodo.24973323>)

> **Important status and transparency notice**
> - **Status:** Unreviewed preprint draft seeking independent verification by analytic number theorists. **It has not received external human peer review.**
> - **Scope:** This preprint proves an **asymptotic, non-effective finiteness statement** (at most finitely many counterexamples). **The full Erdős Problem 287 remains OPEN** over the intermediate finite range $3001 q_{\mathrm{cert}} - 1 < M < M_{\mathrm{as}}$, where $q_{\mathrm{cert}} := 7 \cdot 2681322425 \cdot 2^{3309} + 1$ is the 1007-digit anchor prime of a separate Lean 4.27.0 finite certificate covering $2 \le M \le 3001 q_{\mathrm{cert}} - 1 \approx 7.23 \times 10^{1009}$.
> - **AI-assistance disclosure:** Portions of the drafting, algebraic bookkeeping, internal adversarial auditing, and finite verification scripts in this repository were developed with AI assistance. All mathematical claims are presented as explicit, self-contained written proofs in `paper/erdos287_asymptotic_preprint.tex` for independent human scrutiny; the Python scripts check only finite rational constants, polytope vertices, and discrete models, not the universal analytic estimates.

---

## Main Theorem (Asymptotic Finiteness)

There exists a non-effective integer $M_{\mathrm{as}}$ such that, for every integer $M \ge M_{\mathrm{as}}$, every integer $2 \le a \le M$, and every strictly increasing finite integer sequence
$$a = d_1 < d_2 < \cdots < d_\ell = M, \qquad d_{j+1} - d_j \le 2 \quad (1 \le j < \ell),$$
one has
$$\sum_{j=1}^{\ell} \frac{1}{d_j} \ne 1.$$

---

## Repository Contents

- `paper/erdos287_asymptotic_preprint.tex` — Complete self-contained `amsart` LaTeX manuscript (~127 KB, 2,604 lines; builds cleanly with zero errors via Tectonic / `pdflatex`).
- `paper/erdos287_asymptotic_preprint.pdf` — Compiled 42-page PDF (`amsart`, built cleanly with Tectonic 0.17.0, zero LaTeX errors and zero duplicate hyperlink anchors).
- `paper/README_FOR_REFEREES.md` — One-page dependency map and **30-minute 3-point priority verification checklist**.
- `paper/check_tex_syntax.py` — Dependency-free static check of LaTeX braces, environments, labels, references, citations, and formatting.
- `paper/verify_asymptotic_constants.py` — Exact rational verification of the 26-class distance graph ($\alpha = 7$, 1,665 independent subsets), geometric margins, linear exponent polytopes, 158,828 Rosser suffix targets, 164 common-divisor lift instances, 170 periodic-mean instances, and 135 curved-window checks.
- `seam_reduction/verify_unconditional_seam_3logM.py` — Zero-floating-point rational verification of an unconditional seam reduction showing that for all $M \ge 2^{3312} < 3001 q_{\mathrm{cert}} - 1$, with $T = \lfloor 3 \log M \rfloor$ and $y = M/T$, proving the single open covariance/rough-pair lower bound below would close the entire remaining problem.

---

## 30-Minute Priority Verification Guide (Where to Try to Break the Proof First)

1. **Two-stage Rosser pruning and the $s=2$ boundary (§3.3, Lemma 3.3):** Check the fixed-$s$ hypotheses following (3.5), the first-failure identity, the two actual prime segments, the half-integer cutoff $D_* = \lfloor D \rfloor + \frac{1}{2}$, and the sequential limit $X \to \infty$ followed by $\varepsilon \downarrow 0$ (Lichtman's linear-sieve main term is invoked only at fixed $s > 2$).
2. **Collision, centering, and common-divisor lifting ledger (§6.2–§6.4, (6.4)–(6.9), (5.2)):** Follow the six-step accounting ledger in order, checking each term's own periodic mean, Möbius coprimality expansion on $RC, CR, CC$, the retained $H^{-2}$ before the square root in collision terms, the $2^{5J_2}$ five-axis multiplicity bound, the single actual lift bounded by the sum over all $s$ lifts, and the $\sum s^{-7/4}$ convergence.
3. **Self-contained rough large-sieve row variance (§6.3, Lemma 6.1, (6.7)–(6.8)):** Check the removal of only the principal character modulo $q$, conductor $> y$ reduction, the primitive-character large-sieve Gram row-sum bound, induced-character Möbius expansion, and weighted Cauchy–Schwarz.

---

## Exact Remaining Open Problem for the Full Erdős Problem 287

For every integer $M \ge 2^{3312}$, let $T = \lfloor 3\log M \rfloor$, $y = M/T$, $I_M = (M/2, M-1] \cap \mathbb{Z}$, $N = |I_M|$, $S_y(n) = \mathbf{1}_{P^+(n) \le y}$, and
$$C_T(M) := \#\{n \in I_M : P^+(n) > y \text{ and } P^+(n+1) > y\}.$$
By the unconditional zero-float seam reduction (`seam_reduction/verify_unconditional_seam_3logM.py`), proving
$$C_T(M) > M^{99/100} \qquad \text{for every integer } M \ge 2^{3312}$$
(equivalently, the one-sided negative covariance lower bound $\operatorname{Cov}_{I_M}(S_y(n), S_y(n+1)) > M^{0.99}/N - r_0 r_1$, whereas the predicted Dickman main term is $\frac{1}{2}M\tau^2 \gg M(\log\log M/\log M)^2 \gg M^{0.99}$) would bridge directly to the Lean-verified left endpoint $3001 q_{\mathrm{cert}} - 1$ and resolve the entire Erdős Problem 287.

---

## Reproducibility

```sh
cd paper
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py

cd ../seam_reduction
python3 -B verify_unconditional_seam_3logM.py
```

All three scripts use the Python standard library only and exit with status `0`.
