# Effective Erdős Problem 287 main paper verification

**PASS.** 3063 checks. This run checked arithmetic, local manuscript, external literature, and build checks.

| Check group | Passed |
| --- | ---: |
| External literature sources | 34 |
| Trial function, CRT and exponent polytopes | 248 |
| Presieve identities and quadratic conductors | 77 |
| Fixed-base BV and explicit endpoint constants | 44 |
| Two sieve segments, Euler factors and occupancy | 21 |
| Common lower bound at X0 | 14 |
| 1. Fixed presieve and Fourier errors | 6 |
| 2. Sieve endpoints | 3 |
| 3. Conductor cap and contour | 4 |
| 4. Weighted endpoints | 5 |
| 5. Physical moduli and boxes | 12 |
| 6. Finite centers and overlap | 5 |
| 7. Signed row and Fourier costs | 40 |
| Transfer and lower prime-power certificate | 132 |
| Manuscript consistency | 119 |
| Tectonic compilation | 2299 |

## Results

- L_f = 29169951, R_g = 3146, support slack = 469687/3125000000000.
- Long suffix has 32 vertices and objective maxima -.002, -.006, -.01449.
- Short suffix has 16 vertices and objective maxima -.002, -.15, -.10899.
- Small total has 8 vertices and objective maxima -.017, -.24, -.80199.
- Empty has 4 vertices and objective maxima -.017, -.33, -1.16199.
- AH c_AH lies in (48.8321453354, 48.8321453355). BK Table 15 prints 0.024856. The McCurley quotation gives 9.6459.
- Occupancy gap at t_g=121 is 1271842471/16335000000000. Both finite Rosser tolerances fit below 5003/1350.
- The deterministic 36-hop Pocklington prime-power chain unconditionally excludes every integer in [M_0, B_36], from M_0 = 3001 q_cert (~7.227e1009) through B_0 = 1.964550182...e1010 to the exact 1,026-digit endpoint B_36 = floor(2e * 116946569^127) >= 2.342799175e1025.
- Tectonic 0.17.0 built the 49-page PDF. The final TeX log and compiler transcripts contain zero errors, undefined references or duplicate destinations. Two independent Tectonic passes produced identical PDF bytes.
- PDF SHA-256 — 3b1cc8826374bd897dfbb5354eb6f71045c5027c572c020507210734e973a372
- Compiler diagnostics: 0 errors and 0 warnings.
- PyMuPDF: 49 pages at 612 × 792 pt; minimum text-to-page-edge clearance 318021/4096 pt; 379 internal and 24 external links; unrepaired PDF.

The sufficient upper threshold is $M_{\mathrm{eff}}=2^{2^{k^{11}+1}}$, with $k=26\cdot2^{29169951}$, and the 36-hop Pocklington chain excludes $[M_0,B_{36}]$ with $B_{36}=\lfloor 2\mathrm{e}\,116946569^{127}\rfloor\ge 2.342799175\times10^{1025}$. Within this standalone verification, $[2,M_0)\cup(B_{36},M_{\mathrm{eff}})$ remains open.

The verifier verifies the stated rational/integer inequalities, threshold comparisons, Pocklington primality certificate, and selected displayed constants in the TeX source, conditional on the analytic derivations in the text and the cited external theorems.
The optional external arXiv literature source checks (3 entries) were run.
Bordignon is the checked secondary source for McCurley. No external Lean prefix below M_0 is assumed or checked by this script.
