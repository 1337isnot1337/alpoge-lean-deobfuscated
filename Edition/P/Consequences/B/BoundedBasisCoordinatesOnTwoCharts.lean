/- Reading edition
Combines polynomial degree and height estimates with growth bounds to control basis
expansions in the parameter and its reciprocal.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section NumberField4
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg5 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero2 : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem ht_neg3 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def HasDegreeHeightBound (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem degree_height_bound_zero {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : HasDegreeHeightBound N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, ht_zero2]
  positivity

private theorem degree_height_bound_neg {N : ℕ} {H : ℝ} {p : F[X]} (hp : HasDegreeHeightBound N H p) :
    HasDegreeHeightBound N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, ht_neg3]
  exact hp.2 j

private theorem degree_height_X_pow_mul {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [ht_zero2]; exact hh

end NumberField4

private theorem pow_fifty_le_growth_iterate_three {G : ℕ → ℕ} (hGrowthClosure3 : GrowthClosureProperties) (hG : Good G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, hBProp, -⟩ := hGrowthClosure3 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have hTwoLeG : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((hBProp 2 g (g + 2) 50 hA hB).2.2.1)


private theorem degree_height_bound_mul {F : Type} [Field F] [NumberField F] (hMul : ProductHeightBound)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (hpDvd2 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (hpPrimeHeight : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : HasDegreeHeightBound M H (p * p') := by
  obtain ⟨B, hBDef⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← hBDef] at hpd hph hpDvd2 hpPrimeHeight
  have hgB : g + 2 ≤ B := hBDef ▸ Nat.le_self_pow (by norm_num) _
  have hCubeLeM : 27 * B ^ 3 ≤ M := by
    have hPowSplit : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [hBDef, ← pow_mul, ← pow_add]
    have hTwentySeven : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ hTwentySeven
      _ = (g + 2) ^ 50 := by rw [hPowSplit, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have hScaleNonneg14 : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ hScaleNonneg14 hScaleNonneg14 hpd hpDvd2 hph hpPrimeHeight j).trans ?_
    have hgLeB : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast hCubeLeM
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem finite_chart_of_bounded_coeffs (𝓑 : IntegralBasisData F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, HasDegreeHeightBound M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.BoundedBasisRepr M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem infinity_chart_of_bounded_coeffs (𝓑 : IntegralBasisData F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, HasDegreeHeightBound M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.InverseGridExtension M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem bounded_coordinates_on_both_charts : BasisPropertiesAssembly := by
  intro hL hT hDet hMul size_bound_of_det dual_bound_of_det hSupport hGrowthClosure3 G hG F K _ _ _ _ 𝓑 P y g H hS
  have hSize := size_bound_of_det hL hDet
  have hDual := dual_bound_of_det hT hDet
  have hH : 0 ≤ H := le_trans (by
    unfold height2
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg5 _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨leftData, c1, hTwoLeLeft, hqDegLeft, hqLeftHeight, hc1, hCLeftSpec⟩ := hSize F K 𝓑 g H hH hm hS.hSuccDegreeLePow hS.table
  obtain ⟨rightData, c2, hTwoLe, hqDegree, hqRightHeight, hcBound, hCRightSpec⟩ := hDual F K 𝓑 g H hH hm hS.hSuccDegreeLePow hS.table
  obtain ⟨baseData, e, ht', hOmega, hd', hD', hBasisAux, hBasisSpec6⟩ := hSupport F K 𝓑
  have hm' : baseData.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have hdAux : ∀ l, baseData.d l ≤ g := fun l => (hd' l).symm ▸ hS.hSuccDegreeLePow _
  have hTableHeight : ∀ l l' a j, ht ((baseData.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := hBasisSpec6 l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, hrLeftDegree, hrLeftHeight, hTableBound, hDLeftSpec⟩ := hSize F K baseData g H hH hm' hdAux hTableHeight
  obtain ⟨r2, d2, hrTwo, hrRightDegree, hrRightHeight, hBoundTwo, hDRightSpec⟩ := hDual F K baseData g H hH hm' hdAux hTableHeight
  simp only [basisBoundFn] at hqDegLeft hqLeftHeight hc1 hqDegree hqRightHeight hcBound hrLeftDegree hrLeftHeight hTableBound hrRightDegree hrRightHeight hBoundTwo
  have hM := pow_fifty_le_growth_iterate_three hGrowthClosure3 hG g
  have hScaleNonneg14 : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have htNe : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : HasDegreeHeightBound (G^[3] g) H (leftData * rightData) := degree_height_bound_mul hMul hM hH hqDegLeft hqLeftHeight (by omega) hqRightHeight
  have R : HasDegreeHeightBound (G^[3] g) H (r1 * r2) := degree_height_bound_mul hMul hM hH hrLeftDegree hrLeftHeight (by omega) hrRightHeight
  refine ⟨leftData * rightData, r1 * r2, mul_ne_zero hTwoLeLeft hTwoLe, mul_ne_zero hr1 hrTwo, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨finite_chart_of_bounded_coeffs 𝓑 (fun l => if l = 0 then leftData * rightData else 0)
        (fun l => by split_ifs; exacts [Q, degree_height_bound_zero hH]) ?_,
        infinity_chart_of_bounded_coeffs 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, degree_height_bound_zero hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [IntegralBasisData.derivativeGenerator, 𝓑.atZero]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [IntegralBasisData.inverseChartDerivativeGenerator, 𝓑.atZero, 𝓑.d_zero]
    | some l =>
      refine ⟨finite_chart_of_bounded_coeffs 𝓑 (fun b => rightData * c1 l b)
        (fun b => degree_height_bound_mul hMul hM hH hqDegree hqRightHeight (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        infinity_chart_of_bounded_coeffs 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => degree_height_bound_neg (degree_height_bound_mul hMul hM hH hrRightDegree hrRightHeight
          (by have := (hTableBound (e.symm l) (e.symm a)).1; omega) (hTableBound _ _).2)) ?_⟩
      · change aeval 𝓑.t (leftData * rightData) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t leftData), mul_assoc, hCLeftSpec l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have hOmegaSymm : baseData.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [hOmega, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -baseData.D (baseData.ω (e.symm l)) := by
          rw [hD', hOmegaSymm, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval baseData.t r1), mul_assoc, hDLeftSpec (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, hOmega b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have hjLeG : (j : ℕ) ≤ g := by have := hS.hSuccDegreeLePow l; omega
    have hdSubLe : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.hSuccDegreeLePow l; omega
    refine ⟨finite_chart_of_bounded_coeffs 𝓑 (fun b => leftData * (X ^ (j : ℕ) * c2 l b))
      (fun b => degree_height_bound_mul hMul hM hH hqDegLeft hqLeftHeight
        (by have := (degree_height_X_pow_mul (k := (j : ℕ)) hScaleNonneg14 (hcBound l b).1 (hcBound l b).2).1; omega)
        (degree_height_X_pow_mul hScaleNonneg14 (hcBound l b).1 (hcBound l b).2).2) ?_,
      infinity_chart_of_bounded_coeffs 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => degree_height_bound_mul hMul hM hH hrLeftDegree hrLeftHeight
        (by
          have := (degree_height_X_pow_mul (k := 𝓑.d l - ((j : ℕ) + 2)) hScaleNonneg14 (hBoundTwo (e.symm l) (e.symm a)).1
            (hBoundTwo _ _).2).1
          omega)
        (degree_height_X_pow_mul hScaleNonneg14 (hBoundTwo _ _).1 (hBoundTwo _ _).2).2) ?_⟩
    · change aeval 𝓑.t (leftData * rightData) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (leftData * rightData) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t leftData * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t rightData * 𝓑.dual l) by rw [map_mul]; ring,
        hCRightSpec l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have hDualSymm : baseData.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [hBasisAux, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          baseData.t ^ (𝓑.d l - ((j : ℕ) + 2)) * baseData.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [hDualSymm, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval baseData.t (r1 * r2) *
            (baseData.t ^ (𝓑.d l - ((j : ℕ) + 2)) * baseData.dual (e.symm l)) =
          aeval baseData.t r1 * baseData.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval baseData.t r2 * baseData.dual (e.symm l)) by rw [map_mul]; ring,
        hDRightSpec (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, hOmega b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end ArithmeticResults.Curves2
