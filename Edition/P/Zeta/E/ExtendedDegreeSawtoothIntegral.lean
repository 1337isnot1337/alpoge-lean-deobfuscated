/- Reading edition
Analyzes the extended degree via floor counts for weights 2/5, 2/5, 1/5, expresses it
through quadratic sawtooth functions, and bounds its integral against x⁻¹ below by an
explicit entropy-type constant.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.Zeta.Q.QuadraticSawtoothIdentityAndIntegral

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter

def quadSawtooth (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma quadSawtooth_eq : quadSawtooth = QuadraticSawtoothIntegral.halfFractMulOneSubFract := rfl

private lemma weights_values : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma weight_pos_le (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := weights_values
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma ev_eq_one_add_sum_sub_floor (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma ev_explicit_values (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := weights_values
  refine ⟨?_, ?_, ?_⟩ <;> rw [ev_eq_one_add_sum_sub_floor, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem ev_sum_eq (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [ev_eq_one_add_sum_sub_floor, Fin.sum_univ_three]
  ring

theorem ev_sum_odd (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [ev_sum_eq]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem floor_sum_lt_ev_pair {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (weight_pos_le u).1.le hx.le)
  have hFloorPairLeSum : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [ev_eq_one_add_sum_sub_floor, ev_eq_one_add_sum_sub_floor]
  linarith

theorem extendedDegree_nonneg (x : ℝ) : 0 ≤ extendedDegree x := by
  unfold extendedDegree
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem extendedDegree_le_half {x : ℝ} (hx : 0 ≤ x) : extendedDegree x ≤ x / 2 := by
  unfold extendedDegree
  have hs : 0 ≤ ∑ v, |complementWeight v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |complementWeight v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma floor_weight_eq_zero {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := weight_pos_le u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem ev_eq_one_of_large {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [ev_eq_one_add_sum_sub_floor]
  simp [floor_weight_eq_zero hx]

private lemma extendedDegree_large_formula {x : ℝ} (hx : 2 / 5 < x) :
    extendedDegree x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := weights_values
  unfold extendedDegree
  simp only [Fin.sum_univ_three, ev_eq_one_of_large hx, complementWeight, h0, h1, h2]
  norm_num
  ring_nf

theorem extendedDegree_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : extendedDegree x = 0 := by
  rw [extendedDegree_large_formula (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem extendedDegree_eq_zero_mid {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : extendedDegree x = 0 := by
  rw [extendedDegree_large_formula h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem extendedDegree_pos_range {x : ℝ} (hx : 2 / 5 < x) (h : 0 < extendedDegree x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [extendedDegree_eq_zero_mid hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [extendedDegree_eq_zero_of_one_le (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma floor_eq_floor_two_mul_div (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have hTwiceHalfLeFloor : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have hFloorLeTwiceHalfAddOne : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast hTwiceHalfLeFloor
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast hFloorLeTwiceHalfAddOne
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem ev_image_finite_card {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := ev_explicit_values x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [floor_eq_floor_two_mul_div ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have hMNonneg : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have hMCastLe : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have hRatioAddOneLe : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem extendedDegree_sawtooth_formula {x : ℝ} (hx : 0 < x) :
    extendedDegree x = x * (2 * quadSawtooth (2 * (1 / (5 * x))) + quadSawtooth (1 / (5 * x)) + quadSawtooth (5 * (1 / (5 * x))) -
      2 * quadSawtooth (3 * (1 / (5 * x))) - quadSawtooth (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := ev_explicit_values x
  obtain ⟨h0, h1, h2⟩ := weights_values
  rw [quadSawtooth_eq, ← QuadraticSawtoothIntegral.tent_eq_sawtooth_comb y]
  unfold extendedDegree
  simp only [Fin.sum_univ_three, e0, e1, e2, complementWeight, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def sawtoothCombo (x : ℝ) : ℝ :=
  2 * quadSawtooth (2 * (1 / (5 * x))) + quadSawtooth (1 / (5 * x)) + quadSawtooth (5 * (1 / (5 * x))) -
    2 * quadSawtooth (3 * (1 / (5 * x))) - quadSawtooth (4 * (1 / (5 * x)))

private lemma quadSawtooth_zero : quadSawtooth 0 = 0 := by
  simp [quadSawtooth]

private lemma extendedDegree_div_eq {x : ℝ} (hx : 0 ≤ x) : extendedDegree x / x = sawtoothCombo x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [sawtoothCombo, quadSawtooth_zero]
  · rw [extendedDegree_sawtooth_formula h, sawtoothCombo]
    field_simp

private lemma sawtoothCombo_eq : sawtoothCombo = fun x => 2 * QuadraticSawtoothIntegral.halfFractMulOneSubFract (2 / 5 / x) + QuadraticSawtoothIntegral.halfFractMulOneSubFract (1 / 5 / x) +
    QuadraticSawtoothIntegral.halfFractMulOneSubFract (1 / x) - 2 * QuadraticSawtoothIntegral.halfFractMulOneSubFract (3 / 5 / x) - QuadraticSawtoothIntegral.halfFractMulOneSubFract (4 / 5 / x) := by
  funext x
  unfold sawtoothCombo
  rw [quadSawtooth_eq, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma sawtoothCombo_integrable (a b : ℝ) : IntervalIntegrable sawtoothCombo volume a b := by
  rw [sawtoothCombo_eq]
  exact (((((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ a b).const_mul 2).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ a b)).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ a b)).sub
    ((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ a b).const_mul 2)).sub (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ a b)

private lemma integral_sawtoothCombo : ∫ x in (0 : ℝ)..1, sawtoothCombo x = indicatorWeight := by
  rw [sawtoothCombo_eq]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [QuadraticSawtoothIntegral.integral_sawtooth_div_unit (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      QuadraticSawtoothIntegral.integral_sawtooth_div_unit (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      QuadraticSawtoothIntegral.integral_sawtooth_div_unit (by norm_num : (0 : ℝ) < 1) le_rfl,
      QuadraticSawtoothIntegral.integral_sawtooth_div_unit (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      QuadraticSawtoothIntegral.integral_sawtooth_div_unit (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := weights_values
    simp only [indicatorWeight, complementWeight, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _
    | exact (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _).const_mul 2
    | exact (((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _).const_mul 2).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _)).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _)
    | exact ((((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _).const_mul 2).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _)).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _)).sub
        ((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _).const_mul 2)
    | exact ((QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _).const_mul 2).add (QuadraticSawtoothIntegral.intervalIntegrable_sawtooth_div _ _ _)

theorem integral_extendedDegree_lower {ε : ℝ} (hε : 0 < ε) : indicatorWeight - ε ≤ ∫ x in Set.Ioc ε 1, extendedDegree x / x := by
  have hZeroLeOne : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => extendedDegree x / x) sawtoothCombo (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le hZeroLeOne] at hx
    exact extendedDegree_div_eq hx.1
  have hI : ∫ x in (0 : ℝ)..1, extendedDegree x / x = indicatorWeight := by
    rw [intervalIntegral.integral_congr hfe, integral_sawtoothCombo]
  have hint : IntervalIntegrable (fun x => extendedDegree x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZeroLeOne]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hZeroLeOne).mp (sawtoothCombo_integrable 0 1)).congr_fun
      (fun x hx => (extendedDegree_div_eq hx.1.le).symm) measurableSet_Ioc
  have hExtendedDeDivLeHalf : ∀ x : ℝ, 0 ≤ x → extendedDegree x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [extendedDegree_le_half h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ extendedDegree x / x := fun x hx => div_nonneg (extendedDegree_nonneg x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have hEpsMemUnitInterval : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hZeroLeOne]
      exact ⟨hε.le, h1.le⟩
    have hIntegrableToEps := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hEpsMemUnitInterval)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc hEpsMemUnitInterval Set.right_mem_uIcc)
    have hIntegralSplit := intervalIntegral.integral_add_adjacent_intervals hIntegrableToEps hi1
    have htail : ∫ x in (0 : ℝ)..ε, extendedDegree x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le hIntegrableToEps intervalIntegrable_const
        (fun x hx => hExtendedDeDivLeHalf x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, extendedDegree x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : indicatorWeight ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on hZeroLeOne hint intervalIntegrable_const
        (fun x hx => hExtendedDeDivLeHalf x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end ZetaTheory.Filter
