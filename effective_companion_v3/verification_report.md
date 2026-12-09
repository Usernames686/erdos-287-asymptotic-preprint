# Effective companion v3 verification

**PASS.** 1328 exact checks. This run checked arithmetic, local manuscript, full upstream provenance, and build checks.

| Check group | Passed |
| --- | ---: |
| Upstream provenance | 60 |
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
| Manuscript consistency | 29 |
| Tectonic compilation | 635 |

## Results

- Asymptotic manuscript fingerprint matched: public v1.0.0 release (Zenodo 10.5281/zenodo.24973324); SHA-256 6e657037006fae59d3effa151ab18ccce7465564fbe0bfd6a08ca8de1a4fd74e.
- Asymptotic manuscript fingerprint matched: internal frozen review baseline; SHA-256 836943788fc3c6af2ff494ed541aadf1c7c1f6cedfd989cf236220d51fc7183e.
- L_f = 29169951, R_g = 3146, support slack = 469687/3125000000000.
- Long suffix has 32 vertices and objective maxima -.002, -.006, -.01449.
- Short suffix has 16 vertices and objective maxima -.002, -.15, -.10899.
- Small total has 8 vertices and objective maxima -.017, -.24, -.80199.
- Empty has 4 vertices and objective maxima -.017, -.33, -1.16199.
- AH c0 lies in (48.8321453354, 48.8321453355). BK Table 15 prints 0.024856. The McCurley quotation gives 9.6459.
- Occupancy gap at t_g=121 is 1271842471/16335000000000. Both finite Rosser tolerances fit below 5003/1350.
- The deterministic 36-hop Pocklington prime-power chain extends continuously from the Lean prefix through B_0 = 1.964550182...e1010 to the exact 1,026-digit endpoint B_36 = floor(2e * 116946569^127) >= 2.342799175e1025.
- Tectonic 0.17.0 built the 27-page PDF. The final TeX log and both compiler transcripts contain zero errors, undefined references or duplicate destinations. The audited and release PDFs match byte for byte.
- PDF SHA-256 — e2654dfd468021dabc881f3f66fb740a73e49a994a043d878ee16640453cbb1f
- Compiler diagnostics: 0 errors and 0 warnings.
- PyMuPDF: 27 pages at 612 × 792 pt; minimum text-to-page-edge clearance 318021/4096 pt; 74 internal and 6 external links; unrepaired PDF.

The sufficient upper threshold is $M_{\mathrm{eff}}^{\mathrm{v3}}=2^{2^{k^{11}+1}}$, with $k=26\cdot2^{29169951}$. The interval of integer maxima between $B_{36}=\lfloor 2e\,116946569^{127}\rfloor\ge 2.342799175\times10^{1025}$ and this threshold remains open.

The verifier verifies the stated rational/integer inequalities, threshold comparisons, Pocklington primality certificate, and selected displayed constants in the TeX source, conditional on the analytic derivations in the text and the cited external theorems.
The optional full upstream fingerprint checks (nine entries) were run.
Bordignon is the checked secondary source for McCurley. The Lean prefix is cited separately from the 36-hop Pocklington certificate chain rerun here.
