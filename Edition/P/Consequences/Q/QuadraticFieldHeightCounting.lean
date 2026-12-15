/- Reading edition
Counts elements of bounded height in a quadratic field by writing each as a scaled root of
an integer quadratic with bounded coefficients, giving about 30·Y⁷ candidates with at most
two roots each.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.N.NormalizedNumberFieldHeights
public import Mathlib.NumberTheory.NumberField.House

public section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Polynomial StatementData

variable {K : Type} [Field K] [NumberField K]

private lemma exists_quadratic_coeffs_of_house_le (hK : finrank ℚ K = 2) {y : K} (hy : IsIntegral ℤ y)
    {B : ℝ} (hB : house y ≤ B) :
    ∃ a b : ℤ, |(a : ℝ)| ≤ 2 * B ∧ |(b : ℝ)| ≤ B ^ 2 ∧ y ^ 2 - a * y + b = 0 := by
  classical
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hy)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hy)
  have hcard : Nat.card (K →ₐ[ℚ] ℂ) = 2 := by rw [← Fintype.card_eq_nat_card, AlgHom.card, hK]
  obtain ⟨σ, τ, hστ, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hu : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) = {σ, τ} := by
    rw [← Finset.coe_inj, Finset.coe_univ, Finset.coe_pair, huniv]
  have hStepError := trace_eq_sum_embeddings (K := ℚ) (E := ℂ) (x := y)
  have hnm := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  rw [hu, Finset.sum_pair hστ, ← ha, eq_intCast, eq_ratCast, Rat.cast_intCast] at hStepError
  rw [hu, Finset.prod_pair hστ, ← hb, eq_intCast, eq_ratCast, Rat.cast_intCast] at hnm
  have hσ : ‖σ y‖ ≤ B := (norm_embedding_le_house y σ.toRingHom).trans hB
  have hτ : ‖τ y‖ ≤ B := (norm_embedding_le_house y τ.toRingHom).trans hB
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← Complex.norm_intCast, hStepError]
    linarith [norm_add_le (σ y) (τ y)]
  · rw [← Complex.norm_intCast, hnm, norm_mul, sq]
    exact mul_le_mul hσ hτ (norm_nonneg _) ((norm_nonneg _).trans hσ)
  · apply (σ : K →+* ℂ).injective
    simp only [AlgHom.coe_toRingHom, map_add, map_sub, map_mul, map_pow, map_intCast, hStepError, hnm,
      map_zero]
    ring

private lemma mulHeight_le_nine_pow (hK : finrank ℚ K = 2) {j : ℕ} {z : K} (hz : ht z ≤ j) :
    Height.mulHeight₁ z ≤ 9 ^ j := by
  rw [mul_height_eq_exp_finrank_mul_ht, hK]
  calc Real.exp (((2 : ℕ) : ℝ) * ht z) ≤ Real.exp ((2 * j : ℕ) : ℝ) := by
        gcongr; push_cast; linarith
    _ = (Real.exp 1 ^ 2) ^ j := by rw [← pow_mul, Real.exp_one_pow]
    _ ≤ 9 ^ j := by
        gcongr
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private noncomputable def scaledRoots [DecidableEq K] (t : ℕ × ℤ × ℤ) : Finset K :=
  ((X ^ 2 - C (t.2.1 : K) * X + C (t.2.2 : K)).roots.toFinset).image (· / (t.1 : K))

omit [NumberField K] in
private lemma scaled_roots_card_le_two [DecidableEq K] (t : ℕ × ℤ × ℤ) :
    (scaledRoots t : Finset K).card ≤ 2 :=
  Finset.card_image_le.trans <| (Multiset.toFinset_card_le _).trans <|
    (card_roots' (X ^ 2 - C (t.2.1 : K) * X + C (t.2.2 : K))).trans <| by compute_degree

private def integerParameterBox (Y : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  Finset.Icc 1 Y ×ˢ Finset.Icc (-(2 * Y ^ 2 : ℤ)) (2 * Y ^ 2) ×ˢ Finset.Icc (-(Y ^ 4 : ℤ)) (Y ^ 4)

private lemma candidates_card_le {Y : ℕ} (hY : 1 ≤ Y) : (integerParameterBox Y).card * 2 ≤ 30 * Y ^ 7 := by
  have e2 : (2 * (Y : ℤ) ^ 2 + 1 - -(2 * (Y : ℤ) ^ 2)).toNat = 4 * Y ^ 2 + 1 := by
    rw [show 2 * (Y : ℤ) ^ 2 + 1 - -(2 * (Y : ℤ) ^ 2) = ((4 * Y ^ 2 + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have hEstimate12 : ((Y : ℤ) ^ 4 + 1 - -(Y : ℤ) ^ 4).toNat = 2 * Y ^ 4 + 1 := by
    rw [show (Y : ℤ) ^ 4 + 1 - -(Y : ℤ) ^ 4 = ((2 * Y ^ 4 + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  rw [integerParameterBox, Finset.card_product, Finset.card_product, Nat.card_Icc, Int.card_Icc,
    Int.card_Icc, e2, hEstimate12, Nat.add_sub_cancel]
  have h2 : 4 * Y ^ 2 + 1 ≤ 5 * Y ^ 2 := by have := Nat.one_le_pow 2 Y hY; omega
  have h4 : 2 * Y ^ 4 + 1 ≤ 3 * Y ^ 4 := by have := Nat.one_le_pow 4 Y hY; omega
  calc Y * ((4 * Y ^ 2 + 1) * (2 * Y ^ 4 + 1)) * 2 ≤ Y * ((5 * Y ^ 2) * (3 * Y ^ 4)) * 2 := by
        gcongr
    _ = 30 * Y ^ 7 := by ring

private lemma mem_scaled_roots_of_height_le3 [DecidableEq K] (hden : HouseAndDenominatorBound) (hK : finrank ℚ K = 2)
    {j : ℕ} {z : K} (hz : ht z ≤ j) : ∃ t ∈ integerParameterBox (9 ^ j), z ∈ scaledRoots t := by
  set Y : ℕ := 9 ^ j with hYDef
  obtain ⟨hHouseBound, D, hD, hint, hDBound2⟩ := hden K z
  have hY : Height.mulHeight₁ z ≤ Y := by
    rw [hYDef]; push_cast; exact mulHeight_le_nine_pow hK hz
  have hDRelation : D ≤ Y := by exact_mod_cast hDBound2.trans hY
  have hy : house ((D : K) * z) ≤ (Y : ℝ) ^ 2 := by
    rw [house_nat_mul, sq]
    exact mul_le_mul (by exact_mod_cast hDRelation) (hHouseBound.trans hY) (house_nonneg z) (by positivity)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_quadratic_coeffs_of_house_le hK hint hy
  rw [← pow_mul] at hb
  have ha' : |a| ≤ 2 * (Y : ℤ) ^ 2 := by exact_mod_cast ha
  have hb' : |b| ≤ (Y : ℤ) ^ 4 := by exact_mod_cast hb
  refine ⟨(D, a, b), ?_, ?_⟩
  · simp only [integerParameterBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hD, hDRelation⟩, abs_le.1 ha', abs_le.1 hb'⟩
  · refine Finset.mem_image.2 ⟨D * z, ?_, by
      have : (D : K) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp⟩
    rw [Multiset.mem_toFinset, mem_roots (Monic.ne_zero (by monicity!))]
    simpa using hab

theorem quadratic_height_count_bound : HeightCountFromHouse := by
  intro hden j K _ _ hK
  classical
  have hsub : {z : K | ht z ≤ j} ⊆
      ↑((integerParameterBox (9 ^ j)).biUnion (scaledRoots (K := K))) :=
    fun z hz ↦ by
      obtain ⟨t, htc, hzt⟩ := mem_scaled_roots_of_height_le3 hden hK hz
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, htc, hzt⟩)
  have hcard : ((integerParameterBox (9 ^ j)).biUnion (scaledRoots (K := K))).card ≤ quadraticHeightCount j := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 fun t _ ↦
      scaled_roots_card_le_two t).trans ?_)
    rw [smul_eq_mul, quadraticHeightCount, mul_comm 7 j, pow_mul]
    exact candidates_card_le (Nat.one_le_pow _ _ (by norm_num))
  exact (Set.encard_le_encard hsub).trans <| by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard

end ArithmeticResults.HyperellipticHeights
