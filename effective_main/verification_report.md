# Unified effective main paper (v2.0.0) verification

**PASS.** 2278 exact checks. This run checked arithmetic, local manuscript, and build checks.

| Check group | Passed |
| --- | ---: |
| Trial function, CRT and exponent polytopes | 249 |
| Presieve identities and quadratic conductors | 77 |
| Fixed-base BV and explicit endpoint constants | 44 |
| Two sieve segments, Euler factors and occupancy | 22 |
| Common lower bound at X0 | 14 |
| 1. Fixed presieve and Fourier errors | 6 |
| 2. Sieve endpoints | 4 |
| 3. Conductor cap and contour | 6 |
| 4. Weighted endpoints | 7 |
| 5. Physical moduli and boxes | 13 |
| 6. Finite centers and overlap | 5 |
| 7. Signed row and Fourier costs | 25 |
| Transfer and lower prime-power certificate | 132 |
| Manuscript consistency | 30 |
| Tectonic compilation | 1644 |

## Results

- L_f = 29169951, R_g = 3146, support slack = 469687/3125000000000.
- Long suffix has 32 vertices and objective maxima -.002, -.006, -.01449.
- Short suffix has 16 vertices and objective maxima -.002, -.15, -.10899.
- Small total has 8 vertices and objective maxima -.017, -.24, -.80199.
- Empty has 4 vertices and objective maxima -.017, -.33, -1.16199.
- AH c0 lies in (48.8321453354, 48.8321453355). BK Table 15 prints 0.024856. The McCurley quotation gives 9.6459.
- Occupancy gap at t_g=121 is 1271842471/16335000000000. Both finite Rosser tolerances fit below 5003/1350.
- The deterministic 36-hop Pocklington prime-power chain extends continuously from the Lean prefix through B_0 = 1.964550182...e1010 to the exact 1,026-digit endpoint B_36 = floor(2e * 116946569^127) >= 2.342799175e1025.
- Tectonic 0.17.0 built the 63-page PDF. The final TeX log and both compiler transcripts contain zero errors, undefined references or duplicate destinations. The audited and release PDFs match byte for byte.
- PDF SHA-256 — 2f55e6c08dda7fb99c7b4de29882b69d52ec79ed1520bd84fbbd767e1f138223
- Compiler diagnostics: 0 errors and 0 warnings.
- PyMuPDF: 63 pages at 612 × 792 pt; minimum text-to-page-edge clearance 318021/4096 pt; 263 internal and 17 external links; unrepaired PDF.

The sufficient upper threshold is $M_{\mathrm{eff}}^{\mathrm{v3}}=2^{2^{k^{11}+1}}$, with $k=26\cdot2^{29169951}$. The interval of integer maxima between $B_{36}=\lfloor 2e\,116946569^{127}\rfloor\ge 2.342799175\times10^{1025}$ and this threshold remains open.

The verifier verifies the stated rational/integer inequalities, threshold comparisons, Pocklington primality certificate, and selected displayed constants in the TeX source, conditional on the analytic derivations in the text and the cited external theorems.
No upstream files outside this directory were read.
Bordignon is the checked secondary source for McCurley. The Lean prefix is cited separately from the 36-hop Pocklington certificate chain rerun here.
