import P287.LemAGenMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace Erdos287.ScaleCover

open Finset

/-- Positive differences are indexed by increasing pairs of points. -/
def increasingPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun uv => uv.1 < uv.2

def gapLCM (S : Finset ℕ) : ℕ :=
  (increasingPairs S).lcm fun uv => uv.2 - uv.1

theorem gapLCM_pos (S : Finset ℕ) : 0 < gapLCM S := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro uv huv
  exact (Nat.sub_pos_of_lt (Finset.mem_filter.mp huv).2).ne'

theorem gap_dvd_gapLCM {S : Finset ℕ} {u v : ℕ}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) : v - u ∣ gapLCM S :=
  Finset.dvd_lcm (f := fun uv : ℕ × ℕ => uv.2 - uv.1)
    (show (u, v) ∈ increasingPairs S from by simp [increasingPairs, hu, hv, huv])

/-- Integer version of `2^t ≤ Δ ≤ (101/100) 2^t`. -/
def AtScale (t Δ : ℕ) : Prop := 2 ^ t ≤ Δ ∧ 100 * Δ ≤ 101 * 2 ^ t

/-- The points and their offsets are fixed before selecting a retained index. -/
structure Design (F : Set ℕ) (S T : Finset ℕ) (G : Set ℕ) : Prop where
  zero_mem : 0 ∈ S
  gap_dvd : ∀ u ∈ S, ∀ v ∈ S, u < v → (v - u ∣ u) ∧ (v - u ∣ v)
  gap_scale : ∀ u ∈ S, ∀ v ∈ S, u < v → ∃ t ∈ T, AtScale t (v - u)
  retained : G ⊆ F
  shifted : ∀ s ∈ G, ∀ t ∈ T, t ≤ s ∧ s - t ∈ F

def overlap (G : Set ℕ) (t : ℕ) : Set ℕ := {s | s ∈ G ∧ t ≤ s ∧ s - t ∈ G}

/-- The least multiple of positive `D` at least `x`, for positive `x`. -/
def roundUp (D x : ℕ) : ℕ := D * ((x - 1) / D + 1)

theorem roundUp_spec {D x : ℕ} (hD : 0 < D) (hx : 0 < x) :
    D ∣ roundUp D x ∧ x ≤ roundUp D x ∧ roundUp D x < x + D := by
  have hlo := Nat.lt_mul_div_succ (x - 1) hD
  have hhi : D * ((x - 1) / D) ≤ x - 1 := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (x - 1) D
  refine ⟨dvd_mul_right _ _, ?_, ?_⟩
  · unfold roundUp
    omega
  · unfold roundUp
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem roundUp_le_of_dvd {D x z : ℕ} (hD : 0 < D) (hx : 0 < x)
    (hxz : x ≤ z) (hd : D ∣ z) : roundUp D x ≤ z := by
  obtain ⟨j, rfl⟩ := hd
  have hbelow : roundUp D x < D * (j + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact (roundUp_spec hD hx).2.2.trans_le (Nat.add_le_add_right hxz D)
  have hquot : (x - 1) / D + 1 < j + 1 :=
    (Nat.mul_lt_mul_left hD).mp hbelow
  exact Nat.mul_le_mul_left D (by omega)

theorem initialDesign (F : Set ℕ) : Design F {0, 1} {0} F := by
  refine ⟨by simp, ?_, ?_, fun _ hs => hs, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 1 := by omega
    decide
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 1 := by omega
    exact ⟨0, by simp, by unfold AtScale; decide⟩
  · intro s hs t ht
    obtain rfl := Finset.mem_singleton.mp ht
    simpa using hs

def extendPoints (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  insert 0 (S.image fun u => roundUp (gapLCM S) (2 ^ t) + u)

/-- A single step of §2. The same translation is used for every old point. -/
theorem extendDesign {F G : Set ℕ} {S T : Finset ℕ} {t : ℕ}
    (h : Design F S T G) (hlarge : 100 * (gapLCM S + S.sup id) ≤ 2 ^ t) :
    Design F (extendPoints S t) (insert t T) (overlap G t) ∧
      (extendPoints S t).card = S.card + 1 := by
  let H := roundUp (gapLCM S) (2 ^ t)
  have hpow : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
  obtain ⟨hHd, hHlo, hHhi⟩ := roundUp_spec (gapLCM_pos S) hpow
  change gapLCM S ∣ H at hHd
  change 2 ^ t ≤ H at hHlo
  change H < 2 ^ t + gapLCM S at hHhi
  have hzero : 0 ∉ S.image (fun u => H + u) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro u _
    omega
  change Design F (insert 0 (S.image (fun u => H + u))) (insert t T) (overlap G t) ∧
    (insert 0 (S.image (fun u => H + u))).card = S.card + 1
  refine ⟨⟨by simp, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu v hv huv
    have hv' := (Finset.mem_insert.mp hv).resolve_left (by omega : v ≠ 0)
    obtain ⟨v', hvS, rfl⟩ := Finset.mem_image.mp hv'
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      have hlt : u' < v' := by omega
      have hshift := (gap_dvd_gapLCM hu' hvS hlt).trans hHd
      obtain ⟨huD, hvD⟩ := h.gap_dvd u' hu' v' hvS hlt
      simpa only [Nat.add_sub_add_left] using
        And.intro (dvd_add hshift huD) (dvd_add hshift hvD)
  · intro u hu v hv huv
    have hv' := (Finset.mem_insert.mp hv).resolve_left (by omega : v ≠ 0)
    obtain ⟨v', hvS, rfl⟩ := Finset.mem_image.mp hv'
    rcases Finset.mem_insert.mp hu with rfl | hu
    · have hvmax : v' ≤ S.sup id := Finset.le_sup (f := id) hvS
      exact ⟨t, Finset.mem_insert_self _ _, by
        unfold AtScale
        omega⟩
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, hr, hrScale⟩ := h.gap_scale u' hu' v' hvS (by omega)
      exact ⟨r, Finset.mem_insert_of_mem hr, by simpa only [Nat.add_sub_add_left]⟩
  · exact fun _ hs => h.retained hs.1
  · intro s hs r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨hs.2.1, h.retained hs.2.2⟩
    · exact h.shifted s hs.1 r hr
  · rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective]
    intro u v huv
    exact Nat.add_left_cancel huv

/-- The direct local input to the finite induction. -/
def HasLargeOverlaps (P : Set ℕ → Prop) : Prop :=
  ∀ G, P G → ∀ b : ℕ, ∃ t ≥ b, P (overlap G t)

theorem existsDesign {F : Set ℕ} {P : Set ℕ → Prop} (hF : P F)
    (hOverlap : HasLargeOverlaps P) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (S T : Finset ℕ) (G : Set ℕ), Design F S T G ∧ P G ∧ S.card = k ∧ T.card + 1 = k := by
  have build (r : ℕ) :
      ∃ (S T : Finset ℕ) (G : Set ℕ), Design F S T G ∧ P G ∧ S.card = r + 2 ∧ T.card + 1 = r + 2 := by
    induction r with
    | zero => exact ⟨{0, 1}, {0}, F, initialDesign F, hF, by decide, by decide⟩
    | succ r ih =>
      obtain ⟨S, T, G, h, hG, hcard, hTcard⟩ := ih
      let b := max (T.sup id + 1) (100 * (gapLCM S + S.sup id))
      obtain ⟨t, ht, htG⟩ := hOverlap G hG b
      have hlarge := le_trans (le_trans (le_max_right (T.sup id + 1) _) ht)
        (Nat.lt_two_pow_self (n := t)).le
      obtain ⟨hnext, hnextCard⟩ := extendDesign h hlarge
      have hfresh : t ∉ T := by
        intro hmem
        have hsup : t ≤ T.sup id := Finset.le_sup (f := id) hmem
        have hlt := le_trans (le_max_left (T.sup id + 1) _) ht
        omega
      exact ⟨extendPoints S t, insert t T, overlap G t, hnext, htG, by omega,
        by rw [Finset.card_insert_of_notMem hfresh]; omega⟩
  obtain ⟨S, T, G, h, hG, hcard, hTcard⟩ := build (k - 2)
  exact ⟨S, T, G, h, hG, by omega, by omega⟩

/-- The common multiple of the positive shifted points in §3. -/
def coefficientLCM (S : Finset ℕ) : ℕ := S.lcm fun u => gapLCM S + u

theorem coefficientLCM_pos (S : Finset ℕ) : 0 < coefficientLCM S := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro u _
  exact (Nat.add_pos_left (gapLCM_pos S) u).ne'

theorem shiftedPoint_dvd_coefficientLCM {S : Finset ℕ} {u : ℕ} (hu : u ∈ S) :
    gapLCM S + u ∣ coefficientLCM S :=
  Finset.dvd_lcm (f := fun u => gapLCM S + u) hu

def coefficient (S : Finset ℕ) (u : ℕ) : ℕ :=
  coefficientLCM S / (gapLCM S + u)

def form (S : Finset ℕ) (u y : ℕ) : ℕ := coefficient S u * y + 1

theorem coefficient_pos {S : Finset ℕ} {u : ℕ} (hu : u ∈ S) :
    0 < coefficient S u :=
  Nat.div_pos (Nat.le_of_dvd (coefficientLCM_pos S) (shiftedPoint_dvd_coefficientLCM hu))
    (Nat.add_pos_left (gapLCM_pos S) u)

theorem coefficient_inj {S : Finset ℕ} {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (heq : coefficient S u = coefficient S v) : u = v := by
  have hmul (w : ℕ) (hw : w ∈ S) :
      coefficient S w * (gapLCM S + w) = coefficientLCM S :=
    Nat.div_mul_cancel (shiftedPoint_dvd_coefficientLCM hw)
  have he := (hmul u hu).trans (hmul v hv).symm
  rw [← heq] at he
  have := Nat.mul_left_cancel (coefficient_pos hu) he
  omega

/-- The common residue `y = 0` avoids every root modulo each prime. -/
theorem forms_admissible (S : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ y : ℕ, ∀ u ∈ S, ¬ p ∣ form S u y := by
  exact ⟨0, fun u _ => by simpa [form] using hp.not_dvd_one⟩

/-- Both cofactors are positive, and both cleared identities use the same numerator
    slope. The right product is exactly one more than the left product. -/
theorem adjacentIdentity {F G : Set ℕ} {S T : Finset ℕ} (h : Design F S T G)
    {u v y : ℕ} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) :
    let C := gapLCM S
    let K := coefficientLCM S
    let Δ := v - u
    let d := (C + u) / Δ
    let f := (C + v) / Δ
    let n := d * form S u y
    0 < d ∧ d ≤ C + S.sup id ∧ f ≤ C + S.sup id ∧ f = d + 1 ∧
      Δ * n = K * y + C + u ∧
      n = (K * y + C + u) / Δ ∧ f * form S v y = n + 1 := by
  dsimp only
  let C := gapLCM S
  let K := coefficientLCM S
  let Δ := v - u
  let d := (C + u) / Δ
  let f := (C + v) / Δ
  have hΔ : 0 < Δ := by dsimp [Δ]; omega
  obtain ⟨huD, hvD⟩ := h.gap_dvd u hu v hv huv
  have hCD := gap_dvd_gapLCM hu hv huv
  have huC : Δ ∣ C + u := dvd_add hCD huD
  have hvC : Δ ∣ C + v := dvd_add hCD hvD
  have hdu : Δ * d = C + u := Nat.mul_div_cancel' huC
  have hfv : Δ * f = C + v := Nat.mul_div_cancel' hvC
  have hadd : C + v = C + u + Δ := by dsimp [Δ]; omega
  have hf : f = d + 1 := by
    apply Nat.mul_left_cancel hΔ
    rw [Nat.mul_add, Nat.mul_one, hdu, hfv, hadd]
  have cleared (w : ℕ) (hw : w ∈ S) (hdiv : Δ ∣ C + w) :
      Δ * ((C + w) / Δ * form S w y) = K * y + C + w := by
    have hmul : (C + w) * coefficient S w = K :=
      Nat.mul_div_cancel' (shiftedPoint_dvd_coefficientLCM hw)
    calc
      _ = (C + w) * (coefficient S w * y + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdiv, form]
      _ = ((C + w) * coefficient S w) * y + C + w := by ring
      _ = _ := by rw [hmul]
  have hleft := cleared u hu huC
  have hright := cleared v hv hvC
  have hadj : f * form S v y = d * form S u y + 1 := by
    apply Nat.mul_left_cancel hΔ
    rw [hright, Nat.mul_add, Nat.mul_one, hleft]
    omega
  exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left (gapLCM_pos S) u) huC) hΔ,
    (Nat.div_le_self _ _).trans (Nat.add_le_add_left (Finset.le_sup (f := id) hu) _),
    (Nat.div_le_self _ _).trans (Nat.add_le_add_left (Finset.le_sup (f := id) hv) _),
    hf, hleft, by rw [← hleft, Nat.mul_div_cancel_left _ hΔ], hadj⟩

/-- Exact integer bounds for the closed parameter interval in §3. -/
def InParameterWindow (S : Finset ℕ) (s y : ℕ) : Prop :=
  7 * 2 ^ s ≤ 8 * (coefficientLCM S * y) ∧
    10 * (coefficientLCM S * y) ≤ 9 * 2 ^ s

/-- The lower bound is the exact ratio from the independent review. -/
theorem dyadicBounds {Δ n t s B A : ℕ} (hscale : AtScale t Δ) (ht : t ≤ s)
    (hlo : 7 * 2 ^ s ≤ 8 * A) (hhi : 10 * A ≤ 9 * 2 ^ s)
    (hB : 10 * B ≤ 2 ^ s) (hn : Δ * n = A + B) :
    175 * 2 ^ (s - t) ≤ 202 * n ∧ 5 * n > 4 * 2 ^ (s - t) ∧ n ≤ 2 ^ (s - t) := by
  let X := (2 : ℕ) ^ (s - t)
  let U := (2 : ℕ) ^ t
  have hU : 0 < U := pow_pos (by decide) _
  have hpow : X * U = 2 ^ s := Nat.pow_sub_mul_pow _ ht
  have hA : A ≤ Δ * n := by omega
  have hlower : (700 * X) * U ≤ (808 * n) * U := by
    calc
      (700 * X) * U = 100 * (7 * 2 ^ s) := by rw [← hpow]; ring
      _ ≤ 100 * (8 * A) := Nat.mul_le_mul_left _ hlo
      _ ≤ 100 * (8 * (Δ * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
      _ = (100 * Δ) * (8 * n) := by ring
      _ ≤ (101 * U) * (8 * n) := Nat.mul_le_mul_right _ hscale.2
      _ = _ := by ring
  have hlower' := (Nat.mul_le_mul_right_iff hU).mp hlower
  have hX : 0 < X := pow_pos (by decide) _
  have hupper : n * (10 * U) ≤ X * (10 * U) := by
    calc
      n * (10 * U) = 10 * (U * n) := by ring
      _ ≤ 10 * (Δ * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hscale.1)
      _ = 10 * A + 10 * B := by rw [hn, Nat.mul_add]
      _ ≤ 10 * 2 ^ s := by omega
      _ = _ := by rw [← hpow]; ring
  change 175 * X ≤ 202 * n ∧ 5 * n > 4 * X ∧ n ≤ X
  exact ⟨by omega, by omega, (Nat.mul_le_mul_right_iff (by omega)).mp hupper⟩

/-- The paper's prime-exclusion lemma follows from the existing checked
    general multiplier lemma in the companion project. -/
theorem primeMultipleExcluded {D : Finset ℕ} {p J M : ℕ}
    (hp : p.Prime) (hJ : 1 ≤ J) (hbig : J * J.factorial < p)
    (hM : M < (J + 1) * p) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (hsum : ∑ d ∈ D, (d : ℚ)⁻¹ = 1) :
    ∀ d ∈ D, ¬ p ∣ d := by
  letI : Fact p.Prime := ⟨hp⟩
  intro d hd hdvd
  apply LemAGen.lemA_gen (p := p) hJ hbig (fun x hx => (hD x hx).1) ?_
    ⟨d, hd, hdvd⟩ hsum
  intro x hx hxdiv
  obtain ⟨j, rfl⟩ := hxdiv
  have hxpos := (hD (p * j) hx).1
  have hxle := (hD (p * j) hx).2
  have hj : 1 ≤ j := by
    by_contra! h
    simp [show j = 0 by omega] at hxpos
  have hj' : j < J + 1 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    simpa only [mul_comm (J + 1) p] using hxle.trans_lt hM
  exact ⟨j, hj, by omega, Nat.mul_comm _ _⟩

private theorem inv_le_chord {n d : ℕ} (hn : 0 < n) (hlo : n ≤ d) (hhi : d ≤ 2 * n) :
    (d : ℚ)⁻¹ ≤ (3 * n - d : ℚ) / (2 * n * n) := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hn.trans_le hlo
  have hlin : (n : ℚ) ≤ d := by exact_mod_cast hlo
  have hupp : (d : ℚ) ≤ 2 * n := by exact_mod_cast hhi
  have hden : (0 : ℚ) < 2 * n * n := by positivity
  rw [← one_div, div_le_div_iff₀ hdQ hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlin) (sub_nonneg.mpr hupp)]

private theorem sum_first_part {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ Ioc n (2 * n), (d : ℚ)⁻¹ ≤ 3 / 4 := by
  have hinterval : Ioc n (2 * n) = Ico (n + 1) (2 * n + 1) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hinterval, Finset.sum_Ico_eq_sum_range, show 2 * n + 1 - (n + 1) = n by omega]
  let f (i : ℕ) : ℚ := ((n + 1 + i : ℕ) : ℚ)⁻¹
  change ∑ i ∈ range n, f i ≤ _
  have hreflect : ∑ i ∈ range n, f (n - 1 - i) = ∑ i ∈ range n, f i :=
    Finset.sum_range_reflect f n
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hden : (0 : ℚ) < 2 * n * n := by positivity
  have hpair (i : ℕ) (hi : i ∈ range n) :
      f i + f (n - 1 - i) ≤ 3 / (2 * n : ℚ) := by
    have hil := Finset.mem_range.mp hi
    let d := n + 1 + i
    let d' := n + 1 + (n - 1 - i)
    have hfirst := inv_le_chord (d := d) hn (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hsecond := inv_le_chord (d := d') hn (by dsimp [d']; omega) (by dsimp [d']; omega)
    have hsum : d + d' = 3 * n + 1 := by dsimp [d, d']; omega
    have hsumQ : (d : ℚ) + d' = 3 * n + 1 := by exact_mod_cast hsum
    calc
      f i + f (n - 1 - i) ≤ ((3 * n - d) / (2 * n * n) +
          (3 * n - d') / (2 * n * n) : ℚ) := add_le_add hfirst hsecond
      _ ≤ _ := by
        rw [← add_div, div_le_div_iff₀ hden (by positivity : (0 : ℚ) < 2 * n)]
        nlinarith [mul_le_mul_of_nonneg_right
          (show (3 * n - d + (3 * n - d') : ℚ) ≤ 3 * n by linarith) (show (0 : ℚ) ≤ 2 * n by positivity)]
  have hbound := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, hreflect, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  have hconst : (n : ℚ) * (3 / (2 * n : ℚ)) = 3 / 2 := by
    field_simp
  rw [hconst] at hbound
  linarith

/-- An elementary rational substitute for the logarithmic tail estimate at
    `M < (5/2)n`. The two groups are bounded by `3/4` and strictly below `1/4`. -/
theorem reciprocalTail_lt_one {D : Finset ℕ} {n M : ℕ} (hn : 0 < n)
    (hM : 2 * M < 5 * n) (hD : D ⊆ Ioc n M) :
    ∑ d ∈ D, (d : ℚ)⁻¹ < 1 := by
  have hsub : D ⊆ Ioc n (2 * n) ∪ Ioc (2 * n) M := by
    intro d hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (hD hd)
    by_cases hd' : d ≤ 2 * n
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hlo, hd'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hd', hhi⟩)
  have hdisj : Disjoint (Ioc n (2 * n)) (Ioc (2 * n) M) := by
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    exact ((Finset.mem_Ioc.mp h₂).1.not_ge) (Finset.mem_Ioc.mp h₁).2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℚ)⁻¹)
    hsub (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Finset.sum_union hdisj] at hsum
  have htail : ∑ d ∈ Ioc (2 * n) M, (d : ℚ)⁻¹ < 1 / 4 := by
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    have hden : (0 : ℚ) < 2 * n := by positivity
    have hcard : 2 * (M - 2 * n) < n := by omega
    have hcardQ : 2 * ((M - 2 * n : ℕ) : ℚ) < n := by exact_mod_cast hcard
    calc
      _ ≤ ∑ _d ∈ Ioc (2 * n) M, (2 * n : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro d hd
        apply inv_anti₀ hden
        exact_mod_cast (Finset.mem_Ioc.mp hd).1.le
      _ = ((M - 2 * n : ℕ) : ℚ) / (2 * n) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, div_eq_mul_inv]
      _ < _ := (div_lt_iff₀ hden).mpr (by linarith)
  linarith [sum_first_part hn]

/-- The gap condition phrased directly in terms of adjacent selected denominators. -/
def GapsAtMostTwo (D : Finset ℕ) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, u < v → (∀ d ∈ D, ¬ (u < d ∧ d < v)) → v - u ≤ 2

/-- With both endpoints selected, the gap condition is equivalent to covering every
    pair of consecutive positions in the window. -/
theorem gaps_iff_pair_cover {D : Finset ℕ} {a M : ℕ}
    (hD : D ⊆ Icc a M) (ha : a ∈ D) (hM : M ∈ D) :
    GapsAtMostTwo D ↔ ∀ i, a ≤ i → i < M → i ∈ D ∨ i + 1 ∈ D := by
  constructor
  · intro h i hai hiM
    by_contra! hmiss
    let L := D.filter (· ≤ i)
    let R := D.filter (fun d => i + 1 ≤ d)
    have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hai⟩⟩
    have hR : R.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hM, by omega⟩⟩
    let u := L.max' hL
    let v := R.min' hR
    obtain ⟨hu, hui⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨hv, hiv⟩ := Finset.mem_filter.mp (R.min'_mem hR)
    change u ∈ D at hu
    change u ≤ i at hui
    change v ∈ D at hv
    change i + 1 ≤ v at hiv
    have hgap := h u hu v hv (by omega) (by
      intro d hd hbetween
      by_cases hdi : d ≤ i
      · have hdu : d ≤ u := L.le_max' d (Finset.mem_filter.mpr ⟨hd, hdi⟩)
        omega
      · have hvd : v ≤ d := R.min'_le d (Finset.mem_filter.mpr ⟨hd, by omega⟩)
        omega)
    have hune : u ≠ i := fun he => hmiss.1 (he ▸ hu)
    have hvne : v ≠ i + 1 := fun he => hmiss.2 (he ▸ hv)
    omega
  · intro h u hu v hv huv hbetween
    by_contra! hgap
    have hlu := (Finset.mem_Icc.mp (hD hu)).1
    have hrv := (Finset.mem_Icc.mp (hD hv)).2
    rcases h (u + 1) (by omega) (by omega) with h₁ | h₂
    · exact hbetween _ h₁ (by omega)
    · exact hbetween _ h₂ (by omega)

/-- Membership in the paper's set `E`. Finset denominators are distinct. -/
def GoodMaximum (M : ℕ) : Prop :=
  ∀ (a : ℕ) (D : Finset ℕ), 2 ≤ a → D ⊆ Icc a M → a ∈ D → M ∈ D →
    GapsAtMostTwo D → ∑ d ∈ D, (d : ℚ)⁻¹ ≠ 1

/-- The paper's set `F`, defined by a counterexample in a half-open dyadic block. -/
def badExponents : Set ℕ :=
  {s | ∃ M ∈ Ico (2 ^ s) (2 ^ (s + 1)), ¬ GoodMaximum M}

/-- The adjacent obstructions cover every valid minimum denominator. -/
theorem exclude_of_prime_pair {n M p q J d f : ℕ}
    (hn : 0 < n) (hnM : n ≤ M) (hshort : 2 * M < 5 * n)
    (hp : p.Prime) (hq : q.Prime) (hJ : 1 ≤ J)
    (hlargeP : J * J.factorial < p) (hlargeQ : J * J.factorial < q)
    (hwinP : M < (J + 1) * p) (hwinQ : M < (J + 1) * q)
    (hprodP : n = d * p) (hprodQ : n + 1 = f * q) : GoodMaximum M := by
  intro a D ha hD haD hMD hgap hsum
  have hden : ∀ j ∈ D, 0 < j ∧ j ≤ M := by
    intro j hj
    obtain ⟨haj, hjM⟩ := Finset.mem_Icc.mp (hD hj)
    exact ⟨by omega, hjM⟩
  have omitN : n ∉ D := fun hmem =>
    primeMultipleExcluded hp hJ hlargeP hwinP hden hsum n hmem
      (hprodP ▸ dvd_mul_left p d)
  have omitNext : n + 1 ∉ D := fun hmem =>
    primeMultipleExcluded hq hJ hlargeQ hwinQ hden hsum (n + 1) hmem
      (hprodQ ▸ dvd_mul_left q f)
  by_cases heq : M = n
  · exact omitN (heq ▸ hMD)
  by_cases hfar : n < a
  · have hsub : D ⊆ Ioc n M := by
      intro j hj
      obtain ⟨haj, hjM⟩ := Finset.mem_Icc.mp (hD hj)
      exact Finset.mem_Ioc.mpr ⟨by omega, hjM⟩
    exact (reciprocalTail_lt_one hn hshort hsub).ne hsum
  · have hpair := (gaps_iff_pair_cover hD haD hMD).mp hgap n (by omega) (by omega)
    exact hpair.elim omitN omitNext

/-- The fixed cofactor ceiling and the multiplier bound used for either prime. -/
def cofactorBound (S : Finset ℕ) : ℕ := gapLCM S + S.sup id

def multiplierBound (S : Finset ℕ) : ℕ := 3 * cofactorBound S

def primeThreshold (S : Finset ℕ) : ℕ := multiplierBound S * (multiplierBound S).factorial

/-- A successful pair for a retained index excludes its entire associated block. -/
theorem cover_of_successful_pair {F G : Set ℕ} {S T : Finset ℕ} (h : Design F S T G)
    {s y u v : ℕ} (hs : s ∈ G) (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hy : InParameterWindow S s y) (hB : 10 * cofactorBound S ≤ 2 ^ s)
    (hp : (form S u y).Prime) (hq : (form S v y).Prime)
    (hpbig : primeThreshold S < form S u y) (hqbig : primeThreshold S < form S v y) :
    ∃ t ∈ T, t ≤ s ∧ s - t ∈ F ∧
      ∀ M ∈ Ico (2 ^ (s - t)) (2 ^ (s - t + 1)), GoodMaximum M := by
  obtain ⟨t, hT, hscale⟩ := h.gap_scale u hu v hv huv
  obtain ⟨ht, htF⟩ := h.shifted s hs t hT
  refine ⟨t, hT, ht, htF, ?_⟩
  let Δ := v - u
  let d := (gapLCM S + u) / Δ
  let f := (gapLCM S + v) / Δ
  let n := d * form S u y
  let J := multiplierBound S
  let X := (2 : ℕ) ^ (s - t)
  obtain ⟨_, hd, hf, _, hnum, _, hnext⟩ := adjacentIdentity h (y := y) hu hv huv
  have hB' : 10 * (gapLCM S + u) ≤ 2 ^ s :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.le_sup (f := id) hu) _)).trans hB
  obtain ⟨_, hstrong, hnX⟩ := dyadicBounds hscale ht hy.1 hy.2 hB' (by simpa only [Nat.add_assoc] using hnum)
  change 5 * n > 4 * X at hstrong
  change n ≤ X at hnX
  change d ≤ cofactorBound S at hd
  change f ≤ cofactorBound S at hf
  change f * form S v y = n + 1 at hnext
  intro M hM
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hM
  change X ≤ M at hlo
  rw [pow_succ] at hhi
  change M < X * 2 at hhi
  have hshort : 2 * M < 5 * n := by omega
  have hprimeBound : 3 * n ≤ J * form S u y := by
    calc
      3 * n = (3 * d) * form S u y := by dsimp [n]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  have hprimeBound' : 3 * (n + 1) ≤ J * form S v y := by
    calc
      3 * (n + 1) = (3 * f) * form S v y := by rw [← hnext]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
  have hJ : 1 ≤ J := by
    have hC := gapLCM_pos S
    dsimp [J, multiplierBound, cofactorBound]
    omega
  refine exclude_of_prime_pair (n := n) (J := J) (by omega) (hnX.trans hlo) hshort hp hq hJ
    hpbig hqbig ?_ ?_ rfl hnext.symm
  · rw [Nat.add_mul]
    omega
  · rw [Nat.add_mul]
    omega

/-- An explicit scale threshold suffices for the offset and prime size estimates. -/
def scaleThreshold (S : Finset ℕ) : ℕ :=
  max (10 * cofactorBound S) (8 * (coefficientLCM S * primeThreshold S))

theorem scaleThreshold_spec {S : Finset ℕ} {s y : ℕ} (hs : scaleThreshold S ≤ s)
    (hy : InParameterWindow S s y) :
    10 * cofactorBound S ≤ 2 ^ s ∧ ∀ u ∈ S, primeThreshold S < form S u y := by
  have hpow : s < 2 ^ s := Nat.lt_two_pow_self
  have hB : 10 * cofactorBound S ≤ 2 ^ s :=
    (le_trans (le_max_left _ _) hs).trans hpow.le
  have hsize : 8 * (coefficientLCM S * primeThreshold S) < 8 * (coefficientLCM S * y) := by
    have hfirst : 8 * (coefficientLCM S * primeThreshold S) ≤ s :=
      (le_max_right _ _).trans hs
    have hseven : 2 ^ s ≤ 7 * 2 ^ s := by omega
    exact (hfirst.trans_lt hpow).trans_le (hseven.trans hy.1)
  have hy' : primeThreshold S < y :=
    (Nat.mul_lt_mul_left (coefficientLCM_pos S)).mp
      ((Nat.mul_lt_mul_left (by decide : 0 < 8)).mp hsize)
  refine ⟨hB, fun u hu => hy'.trans_le ?_⟩
  have hcoef : 1 ≤ coefficient S u := coefficient_pos hu
  exact (by simpa only [one_mul] using Nat.mul_le_mul_right y hcoef :
    y ≤ coefficient S u * y).trans (Nat.le_succ _)

/-- At any sufficiently large retained exponent a successful prime pair gives the
    associated dyadic block, with all numerical cutoffs discharged. -/
theorem cover_of_eventual_prime_pair {F G : Set ℕ} {S T : Finset ℕ} (h : Design F S T G)
    {s y u v : ℕ} (hs : s ∈ G) (hlarge : scaleThreshold S ≤ s)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) (hy : InParameterWindow S s y)
    (hp : (form S u y).Prime) (hq : (form S v y).Prime) :
    ∃ t ∈ T, t ≤ s ∧ s - t ∈ F ∧
      ∀ M ∈ Ico (2 ^ (s - t)) (2 ^ (s - t + 1)), GoodMaximum M := by
  obtain ⟨hB, hprime⟩ := scaleThreshold_spec hlarge hy
  exact cover_of_successful_pair h hs hu hv huv hy hB hp hq (hprime u hu) (hprime v hv)

/-- The external short-interval prime input, restricted to the forms in §3.
    The threshold is allowed to depend on the fixed point set. -/
def ShortIntervalPrimeSupply (k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k → ∃ s₀ : ℕ, ∀ s ≥ s₀,
    ∃ y u v : ℕ, u ∈ S ∧ v ∈ S ∧ u < v ∧ InParameterWindow S s y ∧
      (form S u y).Prime ∧ (form S v y).Prime

/-- The contradiction uses a local overlap rule and the short-interval prime input.
    `P` is an arbitrary property of index sets; no density is defined here. -/
theorem not_bad_of_overlap_and_prime_supply {P : Set ℕ → Prop} {k : ℕ} (hk : 2 ≤ k)
    (hOverlap : HasLargeOverlaps P) (hNonempty : ∀ G, P G → G.Nonempty)
    (hPrimes : ShortIntervalPrimeSupply k) : ¬ P badExponents := by
  intro hBad
  obtain ⟨S, T, G, h, hG, hcard, _⟩ := existsDesign hBad hOverlap hk
  obtain ⟨s₀, hprime⟩ := hPrimes S hcard
  let b := max s₀ (scaleThreshold S)
  obtain ⟨r, hr, hR⟩ := hOverlap G hG b
  obtain ⟨s, hs⟩ := hNonempty _ hR
  have hsG := hs.1
  have hbs : b ≤ s := hr.trans hs.2.1
  have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hbs
  have hlarge : scaleThreshold S ≤ s := (le_max_right _ _).trans hbs
  obtain ⟨y, u, v, hu, hv, huv, hy, hp, hq⟩ := hprime s hs₀
  obtain ⟨t, _, _, htF, hcovered⟩ :=
    cover_of_eventual_prime_pair h hsG hlarge hu hv huv hy hp hq
  obtain ⟨M, hM, hcounter⟩ := htF
  exact hcounter (hcovered M hM)

#print axioms gapLCM_pos
#print axioms gap_dvd_gapLCM
#print axioms roundUp_spec
#print axioms roundUp_le_of_dvd
#print axioms initialDesign
#print axioms extendDesign
#print axioms existsDesign
#print axioms coefficient_pos
#print axioms coefficient_inj
#print axioms forms_admissible
#print axioms adjacentIdentity
#print axioms dyadicBounds
#print axioms primeMultipleExcluded
#print axioms reciprocalTail_lt_one
#print axioms gaps_iff_pair_cover
#print axioms exclude_of_prime_pair
#print axioms cover_of_successful_pair
#print axioms scaleThreshold_spec
#print axioms cover_of_eventual_prime_pair
#print axioms not_bad_of_overlap_and_prime_supply

end Erdos287.ScaleCover
