# Explicit Double-Exponential Density One for Erdős Problem 287

This directory contains a standalone English amsart preprint and an exact
reproduction package for the explicit double-exponential density theorem at classical level 1/2 (v1.1.0, 22 pages, polished journal-ready edition with two-column Appendix A and modular Lemma/Proposition/Proof structure).

## Mathematical scope

The paper proves an explicit rate for logarithmic density one, upper natural
density one, and double-exponential positive-density bounds for the set of
maximum denominators excluded from Erdős Problem 287. Its proof has three
finite and analytic components:

1. A 63-dimensional degree-14 symmetric polynomial certificate with 218
   nonzero rational coefficients.
2. A Siegel-free prime-distribution argument using the classical level 1/2,
   an explicit endpoint Bombieri–Vinogradov estimate, and finite Selberg
   diagonalization.
3. Geometric and equispaced quadratic-CRT templates, followed by transfer to
   bad dyadic blocks and density estimates.

The preprint cites W. Chen, *An asymptotic resolution of Erdős problem #287*,
Zenodo preprint (2026), DOI
[10.5281/zenodo.24973324](https://doi.org/10.5281/zenodo.24973324),
Concept DOI [10.5281/zenodo.24973323](https://doi.org/10.5281/zenodo.24973323),
and the [source repository](https://github.com/Usernames686/erdos-287-asymptotic-preprint).

## Reproduce

The full default run uses Python 3.9 or later and its standard library. It
recomputes the Gram integrals, all 218 coefficients, CRT bounds, rational
error budgets, density constants, and the corresponding checks against the
adjacent TeX file.

    python3 -B verify_double_exp_density1.py

To check the quoted local literature sources, compile the paper, inspect each
PDF page and link with PyMuPDF, and write verification_report.md, run:

    python3 -B verify_double_exp_density1.py --check-sources --build

The source check reads the local TeX files for arXiv:1309.2730,
arXiv:2002.11068, and arXiv:1809.05226. The default run has no dependency on
those files. The build uses ~/.local/bin/tectonic (or tectonic on PATH) by
default. Set TECTONIC_BIN to select another executable. PyMuPDF is required
for the requested page-boundary and link checks.

For a quick layout iteration that skips the long exact Gram elimination, run:

    python3 -B verify_double_exp_density1.py --check-tex-only

This quick mode only checks displayed constants and the appendix row count.
It is not the release verification run.

## Files

- erdos287_double_exp_density1.tex is the complete English preprint,
  including the exact coefficient table and bibliography.
- erdos287_double_exp_density1.pdf is the Tectonic build.
- verify_double_exp_density1.py contains the standalone integer and
  fractions.Fraction verifier.
- verification_report.md records the source, arithmetic, compiler, PDF,
  geometry, link, and SHA-256 results from the release command.

## Verification scope

The verifier checks exact finite arithmetic conditional on the analytic
arguments in the preprint and the cited external theorems. It does not
formalize the analytic proofs. McCurley's zero-free statement is cited
through Bordignon's 2019 account. The argument uses no distribution exponent
above 1/2, no Lichtman theorem, and no ineffective Siegel theorem.
