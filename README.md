# Erdős Problem 287: Two Standalone Journal-Ready Preprints (Effective Main Theorem & Double-Exponential Density One)

[![Unified Main Paper DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25079898.svg)](https://doi.org/10.5281/zenodo.25079898)
[![Double-Exp Density One DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25079899.svg)](https://doi.org/10.5281/zenodo.25079899)

**Author:** Wankang Chen (Sias University · ORCID [0009-0003-9969-0848](https://orcid.org/0009-0003-9969-0848) · `aaa12345678abcw@qq.com`)  
- **Paper 2 (Recommended First Read) — Independent Classical Level-$1/2$ Double-Exponential Density One (v1.3.0, 33 pp.):** Zenodo DOI <https://doi.org/10.5281/zenodo.25079899> (all versions Concept DOI: <https://doi.org/10.5281/zenodo.25003490>; aiXiv: <https://aixiv.online/abs/2612.03514>)
- **Paper 1 — Unified Effective Main Paper (v2.3.0, 48 pp., single linear proof):** Zenodo DOI <https://doi.org/10.5281/zenodo.25079898> (all versions Concept DOI: <https://doi.org/10.5281/zenodo.24973323>; aiXiv: <https://aixiv.online/abs/2612.03217>; integrates and upgrades v1.0.0 asymptotic preprint <https://doi.org/10.5281/zenodo.24973324>)

> **Important status and transparency notice**
> - **Status:** Unreviewed preprint drafts seeking independent verification by analytic number theorists. **None of these manuscripts has received external human peer review.**
> - **Two-Paper Structure (Zero Overlap / Zero Salami-Slicing; Recommended Reading Order: Paper 2 → Paper 1):**
>   1. **`double_exp_density1/` (Paper 2, 33 pp., Zenodo v1.3.0 `10.5281/zenodo.25079899`):** A completely independent proof using only the classical Bombieri–Vinogradov level $\theta = 1/2$ (zero Lichtman input, zero Siegel theorem, 63-dimensional degree-14 symmetric polynomial with all 218 exact rational coefficients printed in Appendix B), proving explicit double-exponential logarithmic density one, upper natural density one, and positive natural density ($> 1/99$). It does not prove lower natural density one (abstract barrier models are included in Section 6), nor does it exclude all sufficiently large $M$.
>   2. **`effective_main/` (Paper 1, 48 pp., 10 sections, Zenodo v2.3.0 `10.5281/zenodo.25079898`):** Unites the complete level-$27/50$ two-stage Rosser + Maynard–Tao analytic framework and the Siegel-free effective threshold $M_{\mathrm{eff}} = 2^{2^{k^{11}+1}}$ ($k = 26 \cdot 2^{29{,}169{,}951}$) into one linear, single-parameter-track proof with zero forward logical dependencies, itemized nine-factor counting budget (Table 2), and the 36-hop deterministic Pocklington lower frontier $B_{36} = \lfloor 2\mathrm{e} \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$ (§10, with all 37 witness primes $Q_0,\dots,Q_{36}$ and endpoints $B_0,\dots,B_{36}$ printed verbatim in Table 4).
>   - **Open range:** Within the standalone verification in this repository, Paper 1 unconditionally excludes $[M_0, B_{36}] \cup [M_{\mathrm{eff}}, \infty)$ (where $M_0 \approx 7.23 \times 10^{1009}$), leaving the finite range $[2, M_0) \cup (B_{36}, M_{\mathrm{eff}})$ open within this standalone verification (apart from whatever smaller initial prefix independent published sources certify).
> - **External literature audit note:** Akbary–Hambrook (2015, arXiv:1309.2730 Thm. 1.2) and Broadbent–Kadiri–Lumley–Ng–Wilk (2021, arXiv:2002.11068 Thm. 1 & Table 15) were checked directly against their arXiv TeX sources; McCurley (1984, Thm. 1.1) is quoted via Bordignon (2019, arXiv:1809.05226), with all exact constants cross-checked programmatically.
> - **AI-assistance disclosure:** Both manuscripts include an identical upfront disclosure at the end of Section 1: AI-assisted tools were used during exposition drafting, algebraic bookkeeping, and script construction; all mathematical claims are presented as complete written proofs in the `.tex`/`.pdf` manuscripts for independent human scrutiny, and the Python scripts verify only finite rational/integer constants, polynomial certificates, and Pocklington congruences, not the universal analytic proofs.

---

## Repository Directory Map

| Directory | Role & Permanent Zenodo DOI | Compiled PDF & Main Results | Standalone Verifiers |
|---|---|---|---|
| **`effective_main/`** *(Primary Unified Paper 1, v2.3.0)* | **Unified single-track main paper** (zero forward references) · DOI [`10.5281/zenodo.25079898`](https://doi.org/10.5281/zenodo.25079898) | `erdos287_effective_main.pdf` (**48 pp.**, 10 sections, Table 2 counting budget, Table 4 with all 37 witnesses, 0 errors/0 warnings): Unconditional Siegel-free upper threshold $M_{\mathrm{eff}} = 2^{2^{k^{11}+1}}$ ($k = 26\cdot 2^{29{,}169{,}951}$) + deterministic 36-hop Pocklington exclusion of $[M_0, B_{36}]$ ($B_{36} \ge 2.342799175 \times 10^{1025}$). | `check_tex_syntax.py`, `verify_asymptotic_constants.py`, `verify_effective_main.py` (2,188 checks) |
| **`double_exp_density1/`** *(Independent Paper 2, v1.3.0)* | **Standalone classical $\theta=1/2$ paper** (recommended first read) · DOI [`10.5281/zenodo.25079899`](https://doi.org/10.5281/zenodo.25079899) | `erdos287_double_exp_density1.pdf` (**33 pp.**, 7 sections + 2 appendices, 0 errors/0 warnings): 63-dim degree-14 polynomial (218 exact coefficients in Appendix B). Beyond $2^{2^{1{,}995{,}971{,}710{,}152{,}462}}$, natural density $> 1/99$ (every $[Y, 169Y)$ contains $[b+1, \lfloor \mathrm{e} b\rfloor]$); beyond $2^{2^{5{,}892{,}380{,}447{,}202{,}925{,}201}}$, explicit logarithmic density $1$ and upper natural density $1$. | `verify_double_exp_density1.py` |
| **`paper/`** *(Frozen v1.0.0 Archive)* | Archived v1.0.0 non-effective asymptotic preprint · DOI [`10.5281/zenodo.24973324`](https://doi.org/10.5281/zenodo.24973324) | `erdos287_asymptotic_preprint.pdf` (42 pp., byte-for-byte unchanged v1.0.0). | `check_tex_syntax.py`, `verify_asymptotic_constants.py` |
| **`effective_companion_v3/`** *(Modular v3 Companion Source)* | Standalone modular Part II source (integrated into `effective_main/`) | `erdos287_effective_companion_v3.pdf` (27 pp., 0 errors/0 warnings). | `verify_effective_v3.py` |
| **`seam_reduction/`** *(Frozen v1.0.0 Archive)* | Unconditional zero-float seam reduction for the remaining open gap | Proves $C_{\lfloor 3\log M\rfloor}(M) > M^{99/100}$ for $M \ge 2^{3312}$ would close the full problem. | `verify_unconditional_seam_3logM.py` |

---

## Main Problem Statement (Erdős Problem 287)

Erdős Problem 287 asks whether there exist integers
$$2 \le a = d_1 < d_2 < \cdots < d_\ell = M, \qquad d_{j+1} - d_j \le 2 \quad (1 \le j < \ell),$$
such that
$$\sum_{j=1}^{\ell} \frac{1}{d_j} = 1.$$
Let $\mathcal{E}$ denote the set of integers $M \ge 2$ excluded as maximum denominators in such representations.

---

## Priority Referee Verification Guides

- **Paper 2 (`double_exp_density1/README_DOUBLE_EXP_DENSITY1.md`):** Recommended first read — standalone classical level-$1/2$ roadmap (no $\theta > 1/2$, no Lichtman, no Siegel theorem).
- **Paper 1 (`effective_main/README_FOR_REFEREES.md`):** Linear 7-point priority checklist covering the unified 10-section proof (§2 `lcm`-CRT & master scale envelope, §3 fixed-base weighted BV & deletion, §4 Lichtman boundary & two-stage Rosser pruning, §5 three-box factorization & Table 2 counting budgets, §6 lifting & Weil–Estermann, §7–§8 rough large-sieve row variance & Abel/hyperbola estimates, §9–§10 26-class occupancy & 37-row Table 4 Pocklington chain).

---

## Reproducibility

All verification scripts use only the Python 3 standard library (`int` and `fractions.Fraction`, zero floating-point core assertions) and exit with status `0`:

```sh
# Paper 1 — Unified Effective Main Paper (v2.3.0, Zenodo 10.5281/zenodo.25079898)
(cd effective_main \
  && python3 -B check_tex_syntax.py \
  && python3 -B verify_asymptotic_constants.py \
  && python3 -B verify_effective_main.py)

# Paper 2 — Independent Double-Exponential Density One (v1.3.0, Zenodo 10.5281/zenodo.25079899)
(cd double_exp_density1 && python3 -B verify_double_exp_density1.py)
```
