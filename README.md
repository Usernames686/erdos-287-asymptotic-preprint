# Erdős Problem 287: Two Standalone Journal-Ready Preprints (Effective Main Theorem & Double-Exponential Density One)

[![Unified Main Paper DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25078083.svg)](https://doi.org/10.5281/zenodo.25078083)
[![Double-Exp Density One DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25078099.svg)](https://doi.org/10.5281/zenodo.25078099)

**Author:** Wankang Chen (Sias University · ORCID [0009-0003-9969-0848](https://orcid.org/0009-0003-9969-0848) · `aaa12345678abcw@qq.com`)  
- **Paper 1 — Unified Effective Main Paper (v2.2.0, 64 pp., human-readable self-contained edition):** Zenodo DOI <https://doi.org/10.5281/zenodo.25078083> (all versions Concept DOI: <https://doi.org/10.5281/zenodo.24973323>; aiXiv: <https://aixiv.online/abs/2612.03217>; integrates and upgrades v1.0.0 asymptotic preprint <https://doi.org/10.5281/zenodo.24973324>)
- **Paper 2 — Independent Classical Level-$1/2$ Double-Exponential Density One (v1.2.0, 29 pp., human-readable self-contained edition):** Zenodo DOI <https://doi.org/10.5281/zenodo.25078099> (all versions Concept DOI: <https://doi.org/10.5281/zenodo.25003490>)

> **Important status and transparency notice**
> - **Status:** Unreviewed preprint drafts seeking independent verification by analytic number theorists. **None of these manuscripts has received external human peer review.**
> - **Two-Paper Long-Term Publication Structure (Zero Overlap / Zero Salami-Slicing):**
>   1. **`effective_main/` (Paper 1, 64 pp., Zenodo v2.2.0 `10.5281/zenodo.25078083`):** Unites the complete level-$27/50$ two-stage Rosser + Maynard–Tao asymptotic framework (Part I, §2–§8) with the Siegel-free v3 effective threshold $M_{\mathrm{eff}} = 2^{2^{k^{11}+1}}$ ($k = 26 \cdot 2^{29{,}169{,}951}$, Part II, §9–§15) and the 36-hop deterministic Pocklington lower frontier $B_{36} = \lfloor 2e \cdot 116946569^{127}\rfloor \ge 2.342799175 \times 10^{1025}$ (§16, with all 37 witness primes $Q_0,\dots,Q_{36}$ and endpoints $B_0,\dots,B_{36}$ printed verbatim in Table 3) into a single self-contained paper.
>   2. **`double_exp_density1/` (Paper 2, 29 pp., Zenodo v1.2.0 `10.5281/zenodo.25078099`):** A completely independent proof using only the classical Bombieri–Vinogradov level $\theta = 1/2$ (zero Lichtman input, zero Siegel theorem, 63-dimensional degree-14 symmetric polynomial with all 218 exact rational coefficients printed in Appendix B), proving explicit double-exponential logarithmic density one, upper natural density one, and positive natural density ($> 1/99$).
>   - **Open range:** Within the standalone verification in this repository, Paper 1 unconditionally excludes $[M_0, B_{36}] \cup [M_{\mathrm{eff}}, \infty)$ (where $M_0 \approx 7.23 \times 10^{1009}$), leaving the finite ranges $[2, M_0)$ and $(B_{36}, M_{\mathrm{eff}})$ open within this standalone verification (apart from whatever finite prefix external checkable sources cover).
> - **External literature audit note:** Akbary–Hambrook (2015, arXiv:1309.2730 Thm. 1.2) and Broadbent–Kadiri–Lumley–Ng–Wilk (2021, arXiv:2002.11068 Thm. 1 & Table 15) were checked directly against their arXiv TeX sources; McCurley (1984, Thm. 1.1) is quoted via Bordignon (2019, arXiv:1809.05226), with all exact constants cross-checked programmatically.
> - **AI-assistance disclosure:** Portions of the drafting, algebraic bookkeeping, internal adversarial auditing, and finite verification scripts in this repository were developed with AI assistance. All mathematical claims are presented as explicit, self-contained written proofs in the `.tex`/`.pdf` manuscripts for independent human scrutiny; the Python scripts check only finite rational/integer constants, polytope vertices, polynomial certificates, and Pocklington congruences, not the universal analytic proofs.

---

## Repository Directory Map

| Directory | Role & Permanent Zenodo DOI | Compiled PDF & Main Results | Standalone Verifiers |
|---|---|---|---|
| **`effective_main/`** *(Primary Unified Paper 1, v2.2.0)* | **Unified human-readable main paper** (`paper/` + `effective_companion_v3/` merged) · DOI [`10.5281/zenodo.25078083`](https://doi.org/10.5281/zenodo.25078083) | `erdos287_effective_main.pdf` (**64 pp.**, 16 sections, Table 3 with all 37 witnesses, 0 errors/0 warnings): Unconditional Siegel-free upper threshold $M_{\mathrm{eff}} = 2^{2^{k^{11}+1}}$ ($k = 26\cdot 2^{29{,}169{,}951}$) + deterministic 36-hop Pocklington exclusion of $[M_0, B_{36}]$ ($B_{36} \ge 2.342799175 \times 10^{1025}$). | `check_tex_syntax.py`, `verify_asymptotic_constants.py`, `verify_effective_main.py` (2,610 checks) |
| **`double_exp_density1/`** *(Independent Paper 2, v1.2.0)* | **Standalone classical $\theta=1/2$ paper** (logically independent of Paper 1) · DOI [`10.5281/zenodo.25078099`](https://doi.org/10.5281/zenodo.25078099) | `erdos287_double_exp_density1.pdf` (**29 pp.**, 7 sections + 2 appendices, 0 errors/0 warnings): 63-dim degree-14 polynomial (218 exact coefficients in Appendix B). Beyond $2^{2^{1{,}995{,}971{,}710{,}152{,}462}}$, natural density $> 1/99$ (every $[Y, 169Y)$ contains $[b+1, \lfloor e b\rfloor]$); beyond $2^{2^{5{,}892{,}380{,}447{,}202{,}925{,}201}}$, explicit logarithmic density $1$ and upper natural density $1$. | `verify_double_exp_density1.py` |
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

- **Paper 1 (`effective_main/README_FOR_REFEREES.md`):** 7-point priority checklist covering both Part I (§3.3 two-stage Rosser pruning, §6.2–§6.4 collision/lifting ledger, §6.3 rough large-sieve row variance) and Part II (§9 `lcm`-CRT & narrow-transition weight, §10–§11 fixed-base weighted BV & deletion, §12–§15 seven simultaneous threshold bounds, §16.1 36-hop Pocklington chain).
- **Paper 2 (`double_exp_density1/README_DOUBLE_EXP_DENSITY1.md`):** Standalone classical level-$1/2$ roadmap (easiest entry point for fast human verification: no $\theta > 1/2$, no Lichtman, no Siegel theorem).

---

## Reproducibility

All verification scripts use only the Python 3 standard library (`int` and `fractions.Fraction`, zero floating-point core assertions) and exit with status `0`:

```sh
# Paper 1 — Unified Effective Main Paper (v2.2.0, Zenodo 10.5281/zenodo.25078083)
(cd effective_main \
  && python3 -B check_tex_syntax.py \
  && python3 -B verify_asymptotic_constants.py \
  && python3 -B verify_effective_main.py)

# Paper 2 — Independent Double-Exponential Density One (v1.2.0, Zenodo 10.5281/zenodo.25078099)
(cd double_exp_density1 && python3 -B verify_double_exp_density1.py)
```
