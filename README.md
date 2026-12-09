# Erdős Problem 287: Asymptotic, Effective, and Double-Exponential Density Preprints (Seeking Independent Verification)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24973324.svg)](https://doi.org/10.5281/zenodo.24973324)

**Author:** Wankang Chen (`aaa12345678abcw@qq.com`)  
**Zenodo Permanent Record (v1.0.0 Asymptotic Main Paper):** <https://doi.org/10.5281/zenodo.24973324> (all versions: <https://doi.org/10.5281/zenodo.24973323>)

> **Important status and transparency notice**
> - **Status:** Unreviewed preprint drafts seeking independent verification by analytic number theorists. **None of these manuscripts has received external human peer review.**
> - **Scope:** Together, the three manuscripts prove:
>   1. an **asymptotic finiteness theorem** (`paper/`, v1.0.0, frozen unchanged),
>   2. an **unconditional triple-exponential effective upper threshold** $M_{\mathrm{eff}}^{\mathrm{v3}} = 2^{2^{k^{11}+1}}$ ($k = 26 \cdot 2^{29{,}169{,}951}$) plus a **36-hop deterministic Pocklington lower extension** to $B_{36} = \lfloor 2e \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$ (`effective_companion_v3/`), and
>   3. **explicit double-exponential logarithmic density one, upper natural density one, and positive density** using only the classical level $\theta = 1/2$ with no Siegel theorem and no Lichtman input (`double_exp_density1/`).
>   **The full Erdős Problem 287 remains OPEN** over the finite intermediate gap $B_{36} < M < M_{\mathrm{eff}}^{\mathrm{v3}}$.
> - **External literature audit note:** Akbary–Hambrook (2015, arXiv:1309.2730 Thm. 1.2) and Broadbent–Kadiri–Lumley–Ng–Wilk (2021, arXiv:2002.11068 Thm. 1 & Table 15) were checked directly against their arXiv TeX sources; McCurley (1984, Thm. 1.1) is quoted via Bordignon (2019, arXiv:1809.05226), with direct inspection of the 1984 journal PDF noted as pending prior to journal submission.
> - **AI-assistance disclosure:** Portions of the drafting, algebraic bookkeeping, internal adversarial auditing, and finite verification scripts in this repository were developed with AI assistance. All mathematical claims are presented as explicit, self-contained written proofs in the `.tex`/`.pdf` manuscripts for independent human scrutiny; the Python scripts check only finite rational/integer constants, polytope vertices, polynomial certificates, and Pocklington congruences, not the universal analytic proofs.

---

## Three Preprints in This Repository

| Package | Manuscript & Compiled PDF | Main Claim | Standalone Verifier |
|---|---|---|---|
| **`paper/`** *(v1.0.0, frozen unchanged)* | `erdos287_asymptotic_preprint.pdf` (42 pp., DOI `10.5281/zenodo.24973324`) | **Asymptotic finiteness:** $\exists\, M_{\mathrm{as}}$ such that no counterexample has maximum denominator $M \ge M_{\mathrm{as}}$ (level $\theta = 27/50$, two-stage Rosser + Maynard–Tao). | `paper/check_tex_syntax.py`, `paper/verify_asymptotic_constants.py` |
| **`effective_companion_v3/`** *(new in v2.0.0)* | `erdos287_effective_companion_v3.pdf` (27 pp.) | **Unconditional effective window (v3):** Keeping the v1.0.0 main-paper parameters $(\theta,\sigma,\delta)=(27/50,51/100000,1249/5000000)$ unchanged, proves no counterexample for $M \ge M_{\mathrm{eff}}^{\mathrm{v3}} = 2^{2^{k^{11}+1}}$ with $k = 26 \cdot 2^{29{,}169{,}951}$ (no Siegel theorem), and extends the continuous finite lower prefix via a 36-hop deterministic Pocklington chain to $B_{36} = \lfloor 2e \cdot 116946569^{127} \rfloor \ge 2.342799175 \times 10^{1025}$. | `effective_companion_v3/verify_effective_v3.py` |
| **`double_exp_density1/`** *(new in v2.0.0)* | `erdos287_double_exp_density1.pdf` (24 pp.) | **Double-exponential logarithmic density 1 & positive density (classical $\theta = 1/2$):** Pure level-$1/2$, zero-Siegel, 63-dimensional degree-14 symmetric polynomial (218 exact rational coefficients). Beyond $2^{2^{1{,}995{,}971{,}710{,}152{,}462}}$, every $[Y, 169Y)$ contains a full excluded interval $[b+1, \lceil e(b+1)\rceil]$ (natural density $> 1/99$); beyond $Z \ge 2^{2^{5{,}892{,}380{,}447{,}202{,}925{,}201}}$, the non-excluded reciprocal sum is $\le C_{\mathrm{log}} \frac{\log Z}{\log_2\log_2 Z}$ (explicit logarithmic density $1$ and upper natural density $1$). | `double_exp_density1/verify_double_exp_density1.py` |
| **`seam_reduction/`** *(v1.0.0, frozen unchanged)* | `verify_unconditional_seam_3logM.py` | **Unconditional seam reduction:** Proves that for $M \ge 2^{3312}$, proving $C_{\lfloor 3\log M\rfloor}(M) > M^{99/100}$ would close the entire remaining problem. | `seam_reduction/verify_unconditional_seam_3logM.py` |

---

## Main Problem Statement (Erdős Problem 287)

Erdős Problem 287 asks whether there exist integers
$$2 \le a = d_1 < d_2 < \cdots < d_\ell = M, \qquad d_{j+1} - d_j \le 2 \quad (1 \le j < \ell),$$
such that
$$\sum_{j=1}^{\ell} \frac{1}{d_j} = 1.$$
All three preprints target the non-existence of such representations (let $\mathcal{E}$ denote the set of integers $M \ge 2$ excluded as maximum denominators).

---

## 30-Minute Priority Verification Guide for the Main Paper (`paper/`)

1. **Two-stage Rosser pruning and the $s=2$ boundary (§3.3, Lemma 3.3):** Check the fixed-$s$ hypotheses following (3.5), the first-failure identity, the two actual prime segments, the half-integer cutoff $D_* = \lfloor D \rfloor + \frac{1}{2}$, and the sequential limit $X \to \infty$ followed by $\varepsilon \downarrow 0$ (Lichtman's linear-sieve main term is invoked only at fixed $s > 2$).
2. **Collision, centering, and common-divisor lifting ledger (§6.2–§6.4, (6.4)–(6.9), (5.2)):** Follow the six-step accounting ledger in order, checking each term's own periodic mean, Möbius coprimality expansion on $RC, CR, CC$, the retained $H^{-2}$ before the square root in collision terms, the $2^{5J_2}$ five-axis multiplicity bound, the single actual lift bounded by the sum over all $s$ lifts, and the $\sum s^{-7/4}$ convergence.
3. **Self-contained rough large-sieve row variance (§6.3, Lemma 6.1, (6.7)–(6.8)):** Check the removal of only the principal character modulo $q$, conductor $> y$ reduction, the primitive-character large-sieve Gram row-sum bound, induced-character Möbius expansion, and weighted Cauchy–Schwarz.

See `paper/README_FOR_REFEREES.md`, `effective_companion_v3/README_EFFECTIVE_COMPANION_V3.md`, and `double_exp_density1/README_DOUBLE_EXP_DENSITY1.md` for package-specific roadmaps.

---

## Exact Remaining Open Problem for the Full Erdős Problem 287

For every integer $M \ge 2^{3312}$, let $T = \lfloor 3\log M \rfloor$, $y = M/T$, $I_M = (M/2, M-1] \cap \mathbb{Z}$, $N = |I_M|$, $S_y(n) = \mathbf{1}_{P^+(n) \le y}$, and
$$C_T(M) := \#\{n \in I_M : P^+(n) > y \text{ and } P^+(n+1) > y\}.$$
By the unconditional zero-float seam reduction (`seam_reduction/verify_unconditional_seam_3logM.py`), proving
$$C_T(M) > M^{99/100} \qquad \text{for every integer } M \ge 2^{3312}$$
would bridge directly to the Lean-verified left endpoint $3001 q_{\mathrm{cert}} - 1$ (and the 36-hop Pocklington frontier $B_{36} \ge 2.342799175 \times 10^{1025}$) and resolve the entire Erdős Problem 287.

---

## Reproducibility

All five standalone verification scripts use only the Python 3 standard library (exact `int` and `fractions.Fraction` arithmetic, zero floating-point core assertions) and exit with status `0`:

```sh
# 1. Asymptotic main paper (v1.0.0)
(cd paper && python3 -B check_tex_syntax.py && python3 -B verify_asymptotic_constants.py)

# 2. Unconditional seam reduction
(cd seam_reduction && python3 -B verify_unconditional_seam_3logM.py)

# 3. Effective companion v3 (633 standalone checks incl. 36-hop Pocklington chain)
(cd effective_companion_v3 && python3 -B verify_effective_v3.py)

# 4. Double-exponential logarithmic density 1 (218 rational coefficients + exact Gram integrals)
(cd double_exp_density1 && python3 -B verify_double_exp_density1.py)
```
