# Referee Guide: Erdos Problem 287

**Theorem.** There is a non-effective integer $M_{\mathrm{as}}$ such that, for every $M\ge M_{\mathrm{as}}$, no strictly increasing integer sequence with minimum at least $2$, maximum $M$, consecutive gaps at most $2$, and reciprocal sum $1$ exists.

**Scope.** This is an asymptotic, non-effective, unreviewed draft seeking independent verification. The full Erdos problem remains open because the proof gives no effective $M_{\mathrm{as}}$ and does not join that threshold to the finite endpoint $3001q_{\mathrm{cert}}-1\approx7.23\times10^{1009}$, where $q_{\mathrm{cert}}:=7\cdot2681322425\cdot2^{3309}+1$ is the 1007-digit anchor prime of the separate Lean 4.27.0 kernel-verified finite certificate (covering $2\le M\le 3001q_{\mathrm{cert}}-1$; the range $3001q_{\mathrm{cert}}-1 < M < M_{\mathrm{as}}$ remains open). The accompanying Python script checks rational constants and finite models, not the universal analytic estimates.

**Proof dependency map**

```text
Section 2.1 divisibility templates + Section 2.2 distance graph
  -> prime edge in every sufficiently large window
Section 3.1-3.2 one fixed weight and its actual zeroth/first moments
  -> Section 3.3 two-stage Rosser upper sieve and prime-pair moment
  -> mixed residue-class row estimate (3.7)
Section 4 full-shape Rosser boxing and exact Fourier separation
  -> Section 5 common-divisor lifting and sharp composite-modulus completion
  -> Section 6 medium-axis mean square, all centers, row variance, nonzero frequencies
  -> Section 7 no-medium-axis blocks, prime-power removal, low-modulus BV synthesis
Sections 3 and 8 occupancy on the 26-class graph
  -> Section 2.2 denominator pair -> Theorem 1.1 for every M >= M_as
```

**External analytic inputs**

- Lichtman (2025), one-dimensional Rosser linear-sieve main term.
- Weil-Estermann bound for complete Kloosterman sums modulo arbitrary composite moduli, Iwaniec-Kowalski, Corollary 11.12.
- Classical Bombieri--Vinogradov theorem in endpoint-maximal form.
- Mertens' third theorem for the prime product.

The paper derives its Heath-Brown decomposition and the large-sieve row-variance estimate in place. The Maynard-Tao square-weight construction is cited, while the moments needed here are recomputed for the actual unequal slopes.

The optional lower-dimensional trial function in Section 8.3 has been reduced to a remark. Its approximation claim and its integral ratios are not used by the proof.

**Three priority checks for a 30-minute first pass**

1. **Two-stage Rosser pruning and the $s=2$ limit.** Section 3.3, Lemma 3.3, especially the full fixed-$s$ hypotheses following (3.5), the first-failure identity, the two actual prime segments, the half-integer cutoff, and the sequential $X\to\infty$ then $\varepsilon\downarrow0$ limit. The cited sieve estimate is used only for fixed $s>2$.
2. **Collision and common-divisor accounting.** Sections 6.2-6.4, equations (6.4)-(6.9), and (5.2). Follow the six ledger entries in order, including each term's own periodic mean, the retained $H^{-2}$ before the square root, repeated-factor multiplicities, the single actual lift, and the sums over all common divisors and all lifts.
3. **Self-contained rough large-sieve row variance.** Section 6.3, Lemma 6.1 and equations (6.7)-(6.8). Check the removal of only the principal character, the conductor $>y$ reduction, the primitive-character large-sieve derivation and constants, induced-character Möbius expansion, and the de-weighting Cauchy step.

**Reproducibility**

From the submission-package directory, run both commands:

```sh
python3 -B check_tex_syntax.py
python3 -B verify_asymptotic_constants.py
```

Expected result: both scripts exit with code `0`; `check_tex_syntax.py` reports a clean TeX syntax/cross-reference pass, and `verify_asymptotic_constants.py` ends with `PASS: all exact finite checks completed.` The constant script reports, among other finite checks, 1,665 independent subsets of the distance graph, 158,828 exact suffix-target checks, 164 lift cases, 170 periodic-mean cases, and 135 half-open curved-window checks.
