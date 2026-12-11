# Double-Exponential Density-One Verification

PASS. The complete integer/rational verifier and requested optional checks passed.

| Verification item | Count or result |
| --- | ---: |
| Polynomial basis dimension | 241 |
| Nonzero polynomial coefficients parsed and matched | 218 / 218 |
| Exact geometry and threshold constants | 12 / 12 |
| Explicit small CRT instances | 7 / 7 |
| Independent coefficient recurrence | matched for all Gram labels |
| Siegel-free, distribution, sieve, and density budgets | PASS |
| TeX theorem and metadata consistency | PASS |
| Optional arXiv source checks | not requested |
| Tectonic compiler | Tectonic 0.17.0 |
| PDF pages | 33 |
| Compiler warnings / errors | 0 / 0 |
| PDF text blocks checked | 746 |
| Minimum text-to-page margin | 318021/4096 pt |
| Internal / external PDF links | 225 / 19 |
| PDF SHA-256 | f4429262404259fa770f375fc15e919d5a429fa2af5dc7921ef2be555bbc750f |

## Reproduction

    python3 -B verify_double_exp_density1.py --build

The default arithmetic run reads only this verifier and the adjacent TeX source. The optional source mode reads the three local arXiv TeX files. The build confines its Tectonic cache and scratch files to a temporary directory in this package.

The verifier checks finite integer and rational consequences conditional on the analytic proofs in the paper and on the cited external theorems.

## Exact constants

| Name | Value |
| --- | ---: |
| D_pow | 28412857872867825 |
| B_pow | 40917667398878277 |
| D_all | 459206226916542 |
| D_geo | 233824620920751 |
| B_crt | 90997293124836 |
| K_0 | 97798585507623 |
| C_0 | 1995971710152462 |
| G | 9352984836830040 |
| C_1 | 2946190223601462600 |
| C_1' | 5892380447202925201 |
| C_dyad | 5873674477529265121 |
| C_log | 5873674477529265123 |
