# Verification Report — An Effective Theorem for Erdős Problem 287 (v2.1.0)

- Manuscript PDF: `erdos287_effective_main.pdf` (60 pages, Tectonic 0 errors / 0 warnings, SHA-256 `77b450ff8a23a499563e2b76ad83ab73f7f4b2e825119c0cd0c78eff17caa12a`)
- Manuscript TeX: `erdos287_effective_main.tex` (SHA-256 `2b3254391e01043d92d7d9ef43ca14859f5030eabfb647cc1207aaea0f8b42ae`)

## Standalone Verifier Results (Python 3 Standard Library, Exact Arithmetic)

### `check_tex_syntax.py` (exit code 0)
```text
PASS: braces, environments, math delimiters, references, citations, and CJK scan
```

### `verify_asymptotic_constants.py` (exit code 0)
```text
Graph: alpha=7; 1665 independent subsets, 26 maximum
Moments and geometry: gaps 32387547/1250000000, 329/125000, 6601/2000000; e and M>=11120 checked
Rosser long tail      : 32 vertices; maxima -1/500, -3/500, -1449/100000
Rosser short tail     : 16 vertices; maxima -1/500, -3/20, -10899/100000
Rosser total below .09:  8 vertices; maxima -17/1000, -6/25, -80199/100000
Rosser empty sequence :  4 vertices; maxima -17/1000, -33/100, -116199/100000
Open-square budgets checked; double-long=-207/2000, single-long=-46/125
Rosser suffix construction: 158828 exact discrete target checks
Lifts (2)-(4): 164 cases, 4 simultaneous non-coprime extremes; (4) counts=(2384, 1550, 986)
Four periodic means (5): 170 periods, including prime-power overlaps
Double-long curved cover: 135 exact half-open window checks
Divisibility template: k=6, 15 pairs, 1 CRT trials, scale 370 bits
Divisibility template: k=8, 28 pairs, 4 CRT trials, scale 1162 bits
PASS: all exact finite checks completed.
```

### `verify_unconditional_seam_3logM.py` (exit code 0)
```text
ugh 100000 at 62 exact start/breakpoint checks: passed
Rosser tail bound is dominated after T = 100000: passed
D_7 < 1183/1000 and the merged theta(T/8) coefficient is positive: passed
c = 3 positive merged coefficients k=8..12: [(8, True), (9, True), (10, True), (11, False), (12, False)]
c = 31/10 positive merged coefficients k=8..12: [(8, True), (9, True), (10, True), (11, False), (12, False)]
c = 16/5 positive merged coefficients k=8..12: [(8, True), (9, True), (10, True), (11, False), (12, False)]
c=3, k=8 gives E < M^(49/50): passed
c=3.1, k=8 gives E < M^(993/1000), k=9 gives E < M^(994/1000): passed
k=11 at c=3 has a weaker < 995/1000 bound after discarding its negative endpoint: passed
k=10..12 do not improve the c=3.1 endpoint bound: passed
c=3.2 is not closed by this uniform Rosser certificate: confirmed
the Rosser tail and 2 T absorption leave positive exponents for c=3.1: passed
2 T E < M^(99/100) for c=3 and < M^(998/1000) via k=8 for c=3.1: passed
monotonicity endpoint checks for all exponent and error terms: passed
new no-spacing lower bound improves the old six-window bound by > 0.12/log M: passed
All arithmetic checks passed; no floating-point operations were used.
```

### `verify_effective_main.py` (exit code 0)
```text
PASS — 634 checks
```
