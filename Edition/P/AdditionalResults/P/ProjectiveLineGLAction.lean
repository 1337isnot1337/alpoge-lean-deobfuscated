/- Reading edition
Proves basic projective ratio and coordinate identities, shows the induced action of
invertible 2×2 matrices on the projective line is injective, and assembles a normalized
representative and the final count bound.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace CoordinateFamily
variable {K : Type} [Field K]

theorem projective_rep_ne_zero (x : Option K) : projCoords x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem projRatio_projCoords (x : Option K) : projRatio (projCoords x) = x := by cases x <;> simp [projRatio, projCoords]

theorem projRatio_smul {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : projRatio (c • v) = projRatio v := by
  simp [projRatio, hc, mul_div_mul_left]

theorem exists_smul_projective_rep {v : Fin 2 → K} (hWitness : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ projCoords (projRatio v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hWitness (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [projRatio, projCoords, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [projRatio, projCoords, h, div_eq_inv_mul]⟩

theorem inv_mul_vec_mul_vec (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mul_vec_nonzero (u : GL (Fin 2) K) {v : Fin 2 → K} (hWitness : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  hWitness (by rw [← inv_mul_vec_mul_vec u v, h, Matrix.mulVec_zero])

def map26 (u : GL (Fin 2) K) (x : Option K) : Option K := projRatio (u.1.mulVec (projCoords x))

theorem modularAction_projRatio (u : GL (Fin 2) K) {v : Fin 2 → K} (hWitness : v ≠ 0) : map26 u (projRatio v) = projRatio (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := exists_smul_projective_rep hWitness
  rw [map26, h, Matrix.mulVec_smul, projRatio_smul hc]

theorem modularAction_injective (u : GL (Fin 2) K) : Function.Injective (map26 u) :=
  Function.LeftInverse.injective (g := map26 u⁻¹) fun x => by
    rw [map26.eq_1 u, modularAction_projRatio _ (mul_vec_nonzero u (projective_rep_ne_zero x)), inv_mul_vec_mul_vec, projRatio_projCoords]

end CoordinateFamily

theorem normalized_representative_exists : CanonicalHeightProperties → ConjugationPreservesSizeAndHeight → normalizedRepresentative := by
  intro hBound2_2 hHeightBound de hde K _ _ f T
  obtain ⟨C, -, hBound2_2⟩ := hBound2_2 de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, coeffLogHeight de (conjugateMap2 u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, coeffLogHeight de (conjugateMap2 u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := hHeightBound de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (CoordinateFamily.map26 u), h₂, ?_, card_image_of_injective _ (CoordinateFamily.modularAction_injective u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [canonicalHeight_eq_limit, canonicalHeight_eq_limit, CoordinateFamily.map26, (hBound2_2 K g _ (CoordinateFamily.mul_vec_nonzero u (CoordinateFamily.projective_rep_ne_zero x))).2.2.2.2.2,
      (h₃ _).2 (CoordinateFamily.projective_rep_ne_zero x)]

theorem exists_equalizer_of_bilinear_relation : BilinearRelationGivesEqualizer := by
  intro K L _ _ σ σ' a b c e X hX hInj h
  obtain ⟨p, hp, q, hq, r, hr, hpq, pr, hqr⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hqr) (sub_ne_zero.2 hpq.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [projRatio, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => hInj
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem hCombined3 : UniformSmallHeightBasisAndInterpolation → noSpreadCountBound → SmallHeightDescent → normalizedRepresentative → ∀ de, UniformSmallHeightPointBound de := by
  intro hSecondBound hFirstBound height_bound_reduction normalized_representative_exists de hde hFinal
  obtain ⟨C, hC, sup⟩ := hSecondBound de hde
  obtain ⟨c₀, ha⟩ := hFirstBound de C hde hC sup hFinal
  have hb := height_bound_reduction de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have hAPos : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, canonicalHeight4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := normalized_representative_exists de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, canonicalHeight4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have hWPos : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right hWPos hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have hSizeBound : ∀ x ∈ T, canonicalHeight4 f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 hWPos) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases tensorEval2 : ∀ σ σ' : K →+* AlgNumbers, σ ≠ σ' → ¬ AdelicallyClose σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ hSizeBound tensorEval2
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at tensorEval2
  obtain ⟨σ, σ', hσ, tensorEval2⟩ := tensorEval2
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ hSizeBound hσ tensorEval2 with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have hFinrankPos : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (normalized_representative_exists de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos hFinrankPos _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end TwoEmbeddingInterpolation.Resultant3
