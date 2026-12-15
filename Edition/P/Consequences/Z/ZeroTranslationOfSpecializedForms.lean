/- Reading edition
Uses preservation of homogeneity under specialization and invariance under translation by
zero to derive a consequence of the specialized common zero hypothesis.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements

noncomputable section
namespace ArithmeticResults.Curves2

open MvPolynomial ArithmeticCore.V

private lemma isHomogeneous_projectiveForm {F L A : Type} [Field F] [Field L] (z : RationalPoint2 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (projectiveForm2 z H).IsHomogeneous n := by
  unfold projectiveForm2
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma aeval_translate_zero {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem specialized_forms_zero_translation : HankelPowerReduction := by
  classical
  intro hT G hG F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz hPointCondition
  set D₁ := G (g + D₀)
  have hPowerHomogeneous : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (projectiveForm2 z (taylorHankelDet P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le hPointCondition hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := isHomogeneous_projectiveForm z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact hPowerHomogeneous e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact aeval_translate_zero R
  · intro v hv
    have h0 : v = 0 := by
      refine hG F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := hv _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end ArithmeticResults.Curves2
