# Density results for Erdős Problem 287

Working revision of 12 December 2026 · 33 pages · [Previous version v1.3.0](https://doi.org/10.5281/zenodo.25079899)

[Manuscript](erdos287_double_exp_density1.pdf) · [Verification record](VERIFICATION.md)

## Claims and limitations

Theorem 1.1 bounds the number of bad exponents in a moving window by 314. It deduces logarithmic density one and upper natural density one. Theorem 1.2 gives an excluded proportion greater than $1/99$ for every $Z\ge169Y_0$. The argument leaves lower natural density one and eventual exclusion open.

The [companion paper](https://doi.org/10.5281/zenodo.25079898) uses related CRT, sieve and conductor arguments. Its upper-tail conclusion would imply density one. The proofs here use a separate quantitative argument within the classical level $1/2$.

## Points to check

1. Proposition 3.2 and Appendix B specify 218 nonzero coefficients in a 241-dimensional basis. The verifier reconstructs both Gram matrices and checks $4.02004079<M(F)<4.02004080$.
2. Lemmas 4.1–4.3 and Proposition 4.4 use one exceptional-prime choice per window. The forward difference uses the smoothed estimate up to $2Z_X$. For small primitive conductors the count of characters cancels the factor $1/\varphi(f)$.
3. Lemma 4.5 concerns the unrestricted arithmetic sum with excluded primes. On pages 17–20 the products of local measures use only eligible $p\le R$. For $p>R$ each nonconstant shift leaves the support of the test function. A prime can occur on both sides of the starred sum. Check the Stieltjes comparison on $[0,1]$ including both endpoints.
4. Proposition 4.7 on pages 20–21 distinguishes the total weight from prime coordinate zero. Charging each of 63 prime errors separately leaves a normalized margin above $0.00096$.
5. On pages 25–26 follow Proposition 6.2 from 315 hypothetical bad exponents, through Proposition 5.1(2) and the hypotheses of Proposition 4.7, back to the selected bad exponent via Lemma 6.1. The template may vary with the window.
6. Remark 1.3 and Proposition 6.3 concern abstract retained sets with lower natural densities $1/2$ and $4/5$. They give no upper bound on the lower natural density of the actual excluded set.

## Reproduction

Use Python 3.12 with assertions enabled. The first command is a quick structural check. The second reconstructs the exact certificate and can take several minutes.

```sh
python3 -B verify_double_exp_density1.py --check-tex-only
python3 -B verify_double_exp_density1.py
```

In a working copy, add `--build` with Tectonic and PyMuPDF installed to compare both PDF builds and all 218 typeset rows. Pages 31 and 32 contain 110 and 108 rows, respectively. To repeat the external checks add `--check-sources --refs-dir PATH`. That directory must contain the three arXiv TeX sources named in the verifier. The checks cover selected cited passages and finite calculations. The analytic estimates require independent review.
