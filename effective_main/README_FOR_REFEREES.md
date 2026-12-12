# Effective theorem for Erdős Problem 287

Working revision of 12 December 2026 · 49 pages · [Previous version v2.3.0](https://doi.org/10.5281/zenodo.25079898)

[Manuscript](erdos287_effective_main.pdf) · [One-page guide to the lift step](lift_review.pdf) · [Run record](VERIFICATION.md)

## First question for a reader

Can the same array of inner coefficients be used for every outer triple in Lemma 6.4 after the operations in Proposition 7.2? Pages 37–38 and 40–42 give the collision counts, Fourier separation and restoration of the row factors. The guide records which conditions remain inside the sum. This is the main point on which independent verification would be useful.

## Reading map

| Location | Inference to check |
|---|---|
| Theorems 1.1 and 1.2, Remark 1.3 | The upper tail and the closed interval $[M_0,B_{36}]$ are separate claims. The standalone proofs leave $[2,M_0)$ and $(B_{36},M_{\rm eff})$ outside their coverage. |
| Section 2 | Lemma 2.1 and Proposition 2.2 connect the denominator window to a prime edge. Propositions 2.3 and 2.4 and Lemma 2.5 set the template, test function and scales. |
| Section 3 | Lemmas 3.1–3.2, Theorem 3.3 and Proposition 3.4. Check the quantifier order for the common exceptional conductor. The predicate $\mathcal A(D)$ allows all $D$ if $q_1=1$. |
| Section 4 | Proposition 4.1, Lemma 4.2 and Proposition 4.3. Check the Euler factors, deletion identity, and reciprocal change in the Rosser denominator and ratio. |
| Section 5 | Lemmas 5.1–5.3 and Table 2. Check the three-axis budgets, separation costs and physical ranges. |
| Section 6 | Lemmas 6.1–6.4. Check the actual lift, orthogonality, composite-modulus completion and factorization multiplicity. |
| Section 7 | Table 3, Lemma 7.1 and Proposition 7.2. Check the centered products separately from their signed mean, the rough-modulus variance and the sharp sum. |
| Section 8 | Lemma 8.1 and Proposition 8.2. Check slicing in the absence of a medium axis and restoration of the low-modulus term with $n=H$. |
| Sections 9–10 | Check the occupancy inequality, transfer, and 37 witnesses for 36 extensions. In Table 4 the $Q_j,r_j$ are exact. Each displayed $B_j$ is truncated down to seven significant digits. Remark 10.1 discusses further work. |

The companion [density preprint](https://doi.org/10.5281/zenodo.25079899) shares several methods and derives quantitative window bounds at a lower scale with a separate level-$1/2$ argument. No Lean prefix is required by the article.

## Reproduction

Run in this folder with Python 3.12 and assertions enabled. The standard-library commands are

```sh
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py
python3 -B check_dispersion_cases.py
python3 -B verify_effective_main.py
```

For a PDF check in a working copy, install Tectonic and PyMuPDF and run `python3 -B verify_effective_main.py --build`. The recorded run also added `--check-sources --refs-dir PATH --output VERIFICATION.md`, with a local copy of three external TeX sources. The expected paths and hashes are in `verify_effective_main.py`. To typeset the guide run `tectonic lift_review.tex`.

The default verifier performs 730 checks. The larger count in the run record includes external source comparisons and PDF checks. The sample identities in `check_dispersion_cases.py` do not certify the uniform analytic estimates. The two occupancy differences in the records use different denominators. Page 45 subtracts before division by the positive second-moment denominator, whereas the cross-paper check subtracts 7 after division.
