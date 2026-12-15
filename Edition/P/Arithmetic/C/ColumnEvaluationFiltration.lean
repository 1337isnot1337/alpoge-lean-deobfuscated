/- Reading edition
Shows that coordinate monomials of Witt vectors lie in the evaluated filtration at their
index weight, expands evaluation as a sum over monomials, and deduces the column
evaluation filtration bound.
-/

import P.Arithmetic.T.TranslatedWittColumnVanishingCriteria

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

private lemma prod_mem_filtration3 {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : WittMultiIndex fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      evalSpace p K (m + 1) x (indexWeight p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma ev_eq_sum_support {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : CoordPolynomial S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem column_evaluation_filtration_bound : ColumnEvaluationFiltrationBound := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG hBound
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [ev_eq_sum_support]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [ev_eq_sum_support, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hCoeffNe : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (prod_mem_filtration3 (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (prod_mem_filtration3 (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * indexWeight p (1 : ι × κ → ℝ) b + c * indexWeight p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := hBound γ b hCoeffNe
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end ArithmeticCore.FixedDegree2
