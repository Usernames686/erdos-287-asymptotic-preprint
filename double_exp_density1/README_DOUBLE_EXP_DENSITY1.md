# Explicit Double-Exponential Density One for Erdős Problem #287 (v1.3.0)

This directory contains a standalone English `amsart` preprint and an exact
reproduction package for the explicit double-exponential density theorem at
classical level 1/2 (v1.3.0, 33 pages, with explicit scope statement in the
Abstract, Section 2 heuristic overview, small-prime $p=5$ worked example before
Table 2, fully unpacked constants and stepped proofs, Appendix A explicit
constants & exponential-offset comparison, and balanced two-column Appendix B
listing all 218 exact rational polynomial coefficients).

## Mathematical scope

The paper proves an explicit rate for logarithmic density one, upper natural
density one, and double-exponential positive-density bounds for the set of
maximum denominators excluded from Erdős Problem #287. These results do not
establish lower natural density one (abstract barrier models are constructed in
Section 6), nor do they exclude all sufficiently large integers $M$. Its proof
has three finite and analytic components:

1. A 63-dimensional degree-14 symmetric polynomial certificate with 218
   nonzero rational coefficients (printed verbatim in Appendix B, with the
   normalization $h_{15} = -10^{20}$ explained explicitly).
2. A Siegel-free prime-distribution argument strictly at classical level 1/2,
   an explicit endpoint Bombieri–Vinogradov estimate, and finite Selberg
   diagonalization in the convolution algebra $\mathcal{A}_{2k}$.
3. Geometric and equispaced quadratic-CRT templates, followed by transfer to
   bad dyadic blocks, density estimates, and abstract natural-density barrier
   models.

The preprint cites the independent level-27/50 effective main paper: W. Chen,
*An Effective Theorem for Erdős Problem 287: Triple-Exponential Upper Threshold
and 36-Hop Pocklington Lower Frontier* (v2.3.0), Zenodo DOI
[10.5281/zenodo.25079898](https://doi.org/10.5281/zenodo.25079898)
(upgrading v1.0.0 DOI [10.5281/zenodo.24973324](https://doi.org/10.5281/zenodo.24973324);
Concept DOI [10.5281/zenodo.24973323](https://doi.org/10.5281/zenodo.24973323);
aiXiv [2612.03217](https://aixiv.online/abs/2612.03217)),
and the [source repository](https://github.com/Usernames686/erdos-287-asymptotic-preprint).

## Reproduce

The full default run uses Python 3.9 or later and its standard library (zero
floating-point literals). It recomputes the 241×241 Gram integrals, all 218
coefficients, CRT bounds, rational error budgets, density constants, and the
corresponding checks against the adjacent TeX file:

```sh
python3 -B verify_double_exp_density1.py
```

To also compile the paper with Tectonic, inspect each PDF page and link with
PyMuPDF, and write `verification_report.md`, run:

```sh
python3 -B verify_double_exp_density1.py --build
```

Optional external arXiv TeX source checks (for arXiv:1309.2730, arXiv:2002.11068,
and arXiv:1809.05226) can be enabled by passing `--check-sources --refs-dir PATH`.
For a quick layout check that skips the full Gram elimination, run:

```sh
python3 -B verify_double_exp_density1.py --check-tex-only
```

## Files

- `erdos287_double_exp_density1.tex`: complete English preprint, including the
  exact 218-term coefficient table and bibliography.
- `erdos287_double_exp_density1.pdf`: compiled 33-page Tectonic build (0 warnings / 0 errors).
- `verify_double_exp_density1.py`: standalone integer and `fractions.Fraction` verifier.
- `verification_report.md`: arithmetic, compiler, PDF geometry, link, and SHA-256 report.

## Verification scope

The verifier checks exact finite arithmetic conditional on the analytic
arguments in the preprint and the cited external theorems. It does not
formalize the analytic proofs. McCurley's zero-free statement (constant
$R_0 = 9.645908801$) is cited alongside Bordignon's 2019 account. The argument
uses no distribution exponent above 1/2, no Lichtman theorem, and no
ineffective Siegel theorem.
