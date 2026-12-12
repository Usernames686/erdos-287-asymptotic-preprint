import CertifiedMaximum
import P287.StepG3C
import P287.Lower3
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos287.SixRung

open Erdos287.CertifiedMaximum

private theorem prime_of_large_prime_factors {n : ℕ} (hn : 1 < n)
    (hlarge : ∀ r : ℕ, r.Prime → r ∣ n → n < r ^ 2) : n.Prime := by
  by_contra h
  exact (not_lt_of_ge (Nat.minFac_sq_le_self (by omega) h))
    (hlarge n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n))

theorem prime_of_proth_certificate {n s v b fuel : ℕ} (hn : 1 < n)
    (hshape : n - 1 = v * 2 ^ (s + 1)) (hlarge : n < (2 ^ (s + 1)) ^ 2)
    (hfuel : v * 2 ^ s < 2 ^ fuel)
    (hcheck : modPow n fuel b (v * 2 ^ s) = n - 1) : n.Prime := by
  apply prime_of_large_prime_factors hn
  intro r hr hrd
  letI : Fact r.Prime := ⟨hr⟩
  let φ : ZMod n →+* ZMod r := ZMod.castHom hrd (ZMod r)
  have hcast : ((n - 1 : ℕ) : ZMod r) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, (ZMod.natCast_eq_zero_iff _ _).mpr hrd,
      zero_sub]
  let x : ZMod r := (b : ZMod r) ^ v
  have hx : x ^ (2 ^ s) = -1 := by
    have h := congrArg φ (pow_eq_of_modPow_eq hfuel hcheck)
    simpa only [map_pow, map_natCast, ← pow_mul, hcast, x] using h
  have hfull : x ^ (2 ^ (s + 1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have hne : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] at hfull
    exact zero_ne_one hfull
  have hr2 : r ≠ 2 := by
    intro he
    have hd : 2 ∣ n - 1 := by
      rw [hshape, pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
    rw [he] at hrd
    omega
  have hminus : (-1 : ZMod r) ≠ 1 := by
    intro he
    have he' : (2 : ZMod r) = 0 := by linear_combination -he
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he')
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho := orderOf_eq_prime_pow (p := 2) (hx ▸ hminus) hfull
  have hd := ZMod.orderOf_dvd_card_sub_one hne
  rw [ho] at hd
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hd
  exact hlarge.trans_le (Nat.pow_le_pow_left (by omega) _)

theorem prime_of_prime_order_certificate {q p m c fuel : ℕ} (hq : 1 < q) (hp : p.Prime)
    (hshape : q - 1 = m * p) (hlarge : q < p ^ 2)
    (hfu : q - 1 < 2 ^ fuel) (hfm : m < 2 ^ fuel)
    (hfull : modPow q fuel c (q - 1) = 1)
    (hcoprime : Nat.Coprime (modPow q fuel c m + q - 1) q) : q.Prime := by
  apply prime_of_large_prime_factors hq
  intro r hr hrd
  letI : Fact r.Prime := ⟨hr⟩
  letI : Fact p.Prime := ⟨hp⟩
  let φ : ZMod q →+* ZMod r := ZMod.castHom hrd (ZMod r)
  let x : ZMod r := (c : ZMod r) ^ m
  have hx : x ^ p = 1 := by
    have h := congrArg φ (pow_eq_of_modPow_eq hfu hfull)
    simpa only [map_pow, map_natCast, Nat.cast_one, map_one, x, ← pow_mul, hshape] using h
  have hnz : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hx
    exact zero_ne_one hx
  have hne : x ≠ 1 := by
    intro h
    have hh := congrArg φ (pow_eq_of_modPow_eq hfm (rfl : modPow q fuel c m = _))
    have hc : (modPow q fuel c m : ZMod r) = 1 := by
      simp only [map_pow, map_natCast] at hh
      exact hh.symm.trans h
    have hzero : ((modPow q fuel c m + q - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ modPow q fuel c m + q), Nat.cast_add,
        Nat.cast_one, hc, (ZMod.natCast_eq_zero_iff _ _).mpr hrd, add_zero, sub_self]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hrone := Nat.dvd_gcd hd hrd
    rw [hcoprime.gcd_eq_one] at hrone
    exact hr.not_dvd_one hrone
  have ho := orderOf_eq_prime hx hne
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hd
  exact hlarge.trans_le (Nat.pow_le_pow_left (by omega) _)

/-- The original gap conclusion for every representation ending at `M`. -/
def GapAt (M : ℕ) : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
    1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
    s ⟨k - 1, by omega⟩ = M → 3 ≤ PCI.max_gap k s

/-- Adjacent omissions from two prime cofactor certificates apply to every minimum. -/
theorem gapAt_of_pair {p q n M t u d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n = d * p) (hn1 : n + 1 = e * q) (ht : 0 < t) (hu : 0 < u)
    (htp : t * LemAGen.lcmUpto t < p) (huq : u * LemAGen.lcmUpto u < q)
    (hnlo : n + 1 ≤ M) (hmin : 1000 * M + 2718 ≤ 2718 * n)
    (hwin : M < (t + 1) * p) (hwin1 : M < (u + 1) * q) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  have hpMiss := StepG3C.notTermA_sharp hp ht htp hn hk s hmono hfirst hsum (hlast ▸ hwin)
  have hqMiss := StepG3C.notTermA_sharp hq hu huq hn1 hk s hmono hfirst hsum (hlast ▸ hwin1)
  have hlower := Lower3.lower3 hk s hmono hfirst hsum
  rw [hlast] at hlower
  exact PCI.gap_three_of_two_missing hk s (by omega) (hlast ▸ hnlo) hpMiss hqMiss

/-- Check that the supplied positive integer is a common multiple of `1, …, t`. -/
private def dividesAll (L : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (L % (j+1) == 0) && dividesAll L j

private theorem lcmUpto_dvd {L t : ℕ} (h : dividesAll L t = true) : LemAGen.lcmUpto t ∣ L := by
  induction t with
  | zero => exact one_dvd _
  | succ j ih =>
    rw [dividesAll, Bool.and_eq_true] at h
    exact Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h.1)) (ih h.2)

private theorem lcmBelow {t L p : ℕ} (hL : 0 < L) (h : dividesAll L t = true) (hbig : t * L < p) :
    t * LemAGen.lcmUpto t < p :=
  (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL (lcmUpto_dvd h))).trans_lt hbig

section

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def startG : ℕ := 27 * (594 * (18703803 * 2 ^ 3274 + 1)) / 10

def p1 : ℕ := 20236395 * 2 ^ 3275 + 1
def n1 : ℕ := 712 * p1
def q1 : ℕ := n1 + 1
def end1 : ℕ := 27 * n1 / 10

theorem p1_prime : p1.Prime :=
  prime_of_proth_certificate (s := 3274) (v := 20236395) (b := 7) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q1_prime : q1.Prime :=
  prime_of_prime_order_certificate (m := 712) (c := 2) (fuel := 3350)
    (by decide) p1_prime rfl (by decide) (by decide) (by decide) rfl (by decide)

private def common1 : ℕ := 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000

theorem rung1 {M : ℕ} (hlo : startG < M) (hhi : M ≤ end1) : GapAt M := by
  apply gapAt_of_pair (p := p1) (q := q1) (n := n1) (t := 1922) (u := 2)
    p1_prime q1_prime rfl (one_mul q1).symm (by decide) (by decide)
    (lcmBelow (L := common1) (by decide) rfl (by decide)) (by decide)
  · exact (show n1 + 1 ≤ startG + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

def p2 : ℕ := 2317898439 * 2 ^ 3278 + 1
def n2 : ℕ := 2317898439 * 2 ^ 3279 + 1
def end2 : ℕ := 27 * n2 / 10

theorem p2_prime : p2.Prime :=
  prime_of_proth_certificate (s := 3277) (v := 2317898439) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem n2_prime : n2.Prime :=
  prime_of_proth_certificate (s := 3278) (v := 2317898439) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem rung2 {M : ℕ} (hlo : end1 < M) (hhi : M ≤ end2) : GapAt M := by
  apply gapAt_of_pair (p := n2) (q := p2) (n := n2) (t := 2) (u := 5) (e := 2)
    n2_prime p2_prime (one_mul n2).symm (by decide) (by decide) (by decide)
    (by decide) (by decide)
  · exact (show n2 + 1 ≤ end1 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

def p3 : ℕ := 16767339 * 2 ^ 3278 + 1
def n3 : ℕ := 570 * p3
def q3 : ℕ := n3 + 1
def end3 : ℕ := 27 * n3 / 10

theorem p3_prime : p3.Prime :=
  prime_of_proth_certificate (s := 3277) (v := 16767339) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q3_prime : q3.Prime :=
  prime_of_prime_order_certificate (m := 570) (c := 2) (fuel := 3350)
    (by decide) p3_prime rfl (by decide) (by decide) (by decide) rfl (by decide)

private def common3 : ℕ := 104374286823136217652449079400688020170171295235660557427266610007269613183695775873507614824259212568117812398440155187892427294342237831644132917368568504346899707721677437489697782415231494278939742137312546491035455565397519793608525067536810825050855114358939055832202900513257171818825714673129445459895267427119765947326069754660502539508744951512929572841531871979821474765391717082372318657422624751151640871763373219994675969937701124617629050961001877581781352314935195119022252547663240104399656955372792554231620137328675825798460900645085227185467351784820294320350053837629584701771317070532293327121751609539038135886840438072539872429782189160320000

theorem rung3 {M : ℕ} (hlo : end2 < M) (hhi : M ≤ end3) : GapAt M := by
  apply gapAt_of_pair (p := p3) (q := q3) (n := n3) (t := 1539) (u := 2)
    p3_prime q3_prime rfl (one_mul q3).symm (by decide) (by decide)
    (lcmBelow (L := common3) (by decide) rfl (by decide)) (by decide)
  · exact (show n3 + 1 ≤ end2 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

def p4 : ℕ := 17123891 * 2 ^ 3279 + 1
def n4 : ℕ := 632 * p4
def q4 : ℕ := n4 + 1
def end4 : ℕ := 27 * n4 / 10

theorem p4_prime : p4.Prime :=
  prime_of_proth_certificate (s := 3278) (v := 17123891) (b := 3) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q4_prime : q4.Prime :=
  prime_of_prime_order_certificate (m := 632) (c := 2) (fuel := 3350)
    (by decide) p4_prime rfl (by decide) (by decide) (by decide) rfl (by decide)

private def common4 : ℕ := 425038259557431766512614406899003852751181669203474360404965599411700343766203586793273046574018511393192269140365235807349479131352460145530896687924820232239293699139170485144501056821700445474509102517301251002159093584753380848034472538481578539541292874734955023709398107628458086428223126810117752144251074158611342013050488640481320892213319139953172918398360734251647386380183218019813331145578700983236889458185611081123766383348948334271147572501355763067022765347464290897282034542901246953428471192579225490906999704966179789750103820999826814239348054451733741871322029993757927944293525888281823796371005902253917785227235689417397004603802581819821893806637091577734258695065999051068400718439074131177171048582826956220814720000

theorem rung4 {M : ℕ} (hlo : end3 < M) (hhi : M ≤ end4) : GapAt M := by
  apply gapAt_of_pair (p := p4) (q := q4) (n := n4) (t := 1706) (u := 2)
    p4_prime q4_prime rfl (one_mul q4).symm (by decide) (by decide)
    (lcmBelow (L := common4) (by decide) rfl (by decide)) (by decide)
  · exact (show n4 + 1 ≤ end3 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

def p5 : ℕ := 19415367 * 2 ^ 3280 + 1
def n5 : ℕ := 576 * p5
def q5 : ℕ := n5 + 1
def end5 : ℕ := 27 * n5 / 10

theorem p5_prime : p5.Prime :=
  prime_of_proth_certificate (s := 3279) (v := 19415367) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q5_prime : q5.Prime :=
  prime_of_prime_order_certificate (m := 576) (c := 2) (fuel := 3350)
    (by decide) p5_prime rfl (by decide) (by decide) (by decide) rfl (by decide)

private def common5 : ℕ := 387420253152445692342489199655124795554019388921644826136550904685533923164420448347194685348621153490317497449922432005272412888127182036581300962620406712926193066830650313268851668627344001802948098394689558797544531211105769963604577959643352294408116927957851464622559232736222435382279146468647317423210983507701253592338986446617949151185916081839333162648777253464042732156744714450148158881759456185084534493813261270948978692639267650943094055617449079606970034135871040763729447160313316146568462926944464192076406737668566245732022127143664579644770241894477377193141191216310853395743022472711524595192452945164470389333187500943139020324591187376839893934720000

theorem rung5 {M : ℕ} (hlo : end4 < M) (hhi : M ≤ end5) : GapAt M := by
  apply gapAt_of_pair (p := p5) (q := q5) (n := n5) (t := 1555) (u := 2)
    p5_prime q5_prime rfl (one_mul q5).symm (by decide) (by decide)
    (lcmBelow (L := common5) (by decide) rfl (by decide)) (by decide)
  · exact (show n5 + 1 ≤ end4 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

def p6 : ℕ := 20024571 * 2 ^ 3281 + 1
def n6 : ℕ := 504 * p6
def q6 : ℕ := n6 + 1
def end6 : ℕ := 27 * n6 / 10

theorem p6_prime : p6.Prime :=
  prime_of_proth_certificate (s := 3280) (v := 20024571) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q6_prime : q6.Prime :=
  prime_of_prime_order_certificate (m := 504) (c := 2) (fuel := 3350)
    (by decide) p6_prime rfl (by decide) (by decide) (by decide) rfl (by decide)

private def common6 : ℕ := 270042270089695499205872267054112802334002833670849203489259316419915581836927647172083176329358293387568951160156986896909627618221684241192974985595282904027039219640984539238853963471906018413505714800078311022687126546670094698506487299772714580887577574188667980472410691539839617301176931330486773217332873833833430128844423959373715380352118660505876401957416464604342513649112613764009318264585844477784594881394485713776635270625148068717925059737912387180388359683632032671907782836092626748841395860381323452146998829774644139187337751084542732432806868811964436705352320000

theorem rung6 {M : ℕ} (hlo : end5 < M) (hhi : M ≤ end6) : GapAt M := by
  apply gapAt_of_pair (p := p6) (q := q6) (n := n6) (t := 1360) (u := 2)
    p6_prime q6_prime rfl (one_mul q6).symm (by decide) (by decide)
    (lcmBelow (L := common6) (by decide) rfl (by decide)) (by decide)
  · exact (show n6 + 1 ≤ end5 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

/-- The new closed interval `[G + 1, G₃]` with the original sequence and gap. -/
theorem gapAt_six_rung {M : ℕ} (hlo : startG < M) (hhi : M ≤ end6) : GapAt M := by
  by_cases h1 : M ≤ end1
  · exact rung1 hlo h1
  by_cases h2 : M ≤ end2
  · exact rung2 (by omega) h2
  by_cases h3 : M ≤ end3
  · exact rung3 (by omega) h3
  by_cases h4 : M ≤ end4
  · exact rung4 (by omega) h4
  by_cases h5 : M ≤ end5
  · exact rung5 (by omega) h5
  exact rung6 (by omega) hhi

theorem endpoint_exponents : 5 * 3 ^ 2090 ≤ end6 ∧ end6 < 5 * 3 ^ 2091 := by decide

theorem gapAt_five_times_three {k : ℕ} (hlo : 2087 ≤ k) (hhi : k ≤ 2090) :
    GapAt (5 * 3 ^ k) := by
  obtain hk | hk | hk | hk : k = 2087 ∨ k = 2088 ∨ k = 2089 ∨ k = 2090 := by omega
  all_goals subst k; exact gapAt_six_rung (by decide) (by decide)

end

#print axioms prime_of_proth_certificate
#print axioms prime_of_prime_order_certificate
#print axioms gapAt_of_pair
#print axioms rung1
#print axioms rung2
#print axioms rung3
#print axioms rung4
#print axioms rung5
#print axioms rung6
#print axioms gapAt_six_rung
#print axioms endpoint_exponents
#print axioms gapAt_five_times_three

end Erdos287.SixRung
