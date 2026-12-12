# Erdős Problem 287 · Working revisions of 12 December 2026

**Wankang Chen** · Sias University · [ORCID](https://orcid.org/0009-0003-9969-0848)

[Problem 287](https://www.erdosproblems.com/287) asks whether every strictly increasing sequence of integer denominators greater than one whose reciprocals sum to one has a consecutive gap of at least three. Write $M$ for the largest denominator. An excluded $M$ cannot end a representation with all gaps at most two.

These manuscripts are working drafts for independent mathematical review. **The full problem remains open.** Both papers disclose AI assistance in Section 1. The archived versions are available at [the preceding GitHub release](https://github.com/Usernames686/erdos-287-asymptotic-preprint/tree/v2.3.0), [Zenodo for Paper 1](https://doi.org/10.5281/zenodo.25079898) and [Zenodo for Paper 2](https://doi.org/10.5281/zenodo.25079899). Those DOIs refer to the earlier manuscripts.

## Papers and reproducibility materials

| Work | Read | Review and verify | Download |
|---|---|---|---|
| Paper 1 · Effective upper threshold and finite interval | [PDF, 49 pages](effective_main/erdos287_effective_main.pdf) · [TeX](effective_main/erdos287_effective_main.tex) | [One-page guide](effective_main/lift_review.pdf) · [Reading map](effective_main/README_FOR_REFEREES.md) · [Checks](effective_main/VERIFICATION.md) | [Paper 1 ZIP](downloads/Erdos287-main-20261212.zip) |
| Paper 2 · Density and moving windows | [PDF, 33 pages](double_exp_density1/erdos287_double_exp_density1.pdf) · [TeX](double_exp_density1/erdos287_double_exp_density1.tex) | [Reading map](double_exp_density1/README_FOR_REFEREES.md) · [Checks](double_exp_density1/VERIFICATION.md) | [Paper 2 ZIP](downloads/Erdos287-density-20261212.zip) |
| Separate Lean 4 finite prefix | [Endpoint theorem](lean_prefix/src/PrefixEndpoint.lean) · [Definition of GapAt](lean_prefix/src/SixRung.lean) | [Build instructions](lean_prefix/README.md) · [Build record](lean_prefix/BUILD.json) · [Axiom output](lean_prefix/receipts/PrefixEndpoint.log) | [Lean ZIP](downloads/Erdos287-lean-prefix-20261212.zip) |

[SHA-256 for the three ZIP files](downloads/SHA256SUMS.txt) · [Repository checksums](SHA256SUMS.txt)

## Scope of the results

- The separate Lean attachment covers $2\le M<M_0$ with $M_0=3001(7\cdot2681322425\cdot2^{3309}+1)$. It builds on [Reza Ramji's project](https://github.com/Zed-Rez/erdos-287-lean/tree/2b2ecb1022cc3bfe249d9733003d3488f2d3027f). The two main targets report only `propext`, `Classical.choice` and `Quot.sound`. The rebuild script targets macOS on Apple silicon.
- Paper 1, Section 10, treats $M_0\le M\le B_{36}$, where $B_{36}=\lfloor 2e\cdot116946569^{127}\rfloor$. The [exact endpoints](effective_main/table4_exact.json) and [integer checks](evidence/independent-check.txt) cover 37 witnesses and 36 extensions. This interval uses the paper's elementary argument and integer arithmetic. The Lean theorem stops at $M_0-1$.
- Paper 1 also claims exclusion for $M\ge M_{\rm eff}$, where $M_{\rm eff}=2^{2^{k^{11}+1}}$ and $k=26\cdot2^{29169951}$. Independent review is especially welcome on the passage from Proposition 7.2 to Lemma 6.4 and the level-$27/50$ estimate. Even accepting the upper-tail argument, coverage of the entire interval $B_{36}<M<M_{\rm eff}$ remains unresolved.
- Paper 2 uses a separate level-$1/2$ argument. It claims logarithmic density one and upper natural density one for the excluded set, and an excluded proportion greater than $1/99$ for $Z\ge169Y_0$ in $[1,Z]$. Lower natural density one remains open in this argument. The two manuscripts share omission, CRT and sieve methods.

## Reproducing the checks

Use Python 3.12 with assertions enabled. The following commands use the standard library. The last command recomputes the density certificate and can take several minutes.

```sh
python3 -B recheck_287.py
python3 -B lean_prefix/check_replay.py --check-receipts
(cd effective_main && python3 -B check_tex_syntax.py && python3 -B check_dispersion_cases.py && python3 -B verify_asymptotic_constants.py && python3 -B verify_effective_main.py)
(cd double_exp_density1 && python3 -B verify_double_exp_density1.py)
```

To check the typeset tables with PyMuPDF, run `python3 -B evidence/check_pdfs.py`. The receipts check only inspects existing evidence. Follow the [Lean instructions](lean_prefix/README.md) to recompile the proof. The arithmetic checks do not establish the analytic estimates or replace independent review.

Earlier material is preserved in [paper](paper/), [effective_companion_v3](effective_companion_v3/) and [seam_reduction](seam_reduction/).
