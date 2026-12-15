/- Reading edition
Uses nonvanishing of modular transformation denominators and exceptional sets for
polynomial relations to constrain families of distinct modular translates.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace TranslateBoundOfPolynomialRelation

theorem modular_denom_ne_zero (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have hIm := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_im,
    coe_re, zero_mul, add_zero] at hIm
  have hc : σ 1 0 = 0 := by
    have := mul_eq_zero.mp hIm
    rcases this with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_pos.ne'
  have hd : σ 1 1 = 0 := by
    rw [hc] at h
    simpa using h
  have hDet := Matrix.SpecialLinearGroup.det_coe σ
  rw [Matrix.det_fin_two, hc, hd] at hDet
  simp at hDet

end TranslateBoundOfPolynomialRelation

open TranslateBoundOfPolynomialRelation in
theorem translate_bound_of_polynomial_relation : TranslateBoundOfPolynomialRelation := by
  intro w m k γ P hP hinj hrel
  have hN : (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}).Countable :=
    Set.countable_iUnion fun j => hrel.preimage (MulAction.injective (γ j))
  have hsub : {τ : ℍ | Function.Injective fun i => w (γ i • τ)} \
      (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}) ⊆
      {τ : ℍ | ∀ i, P i τ = 0} := by
    rintro τ ⟨hTauMem, hTauEq⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hTauEq
    have hPZero : (fun i => P i τ) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hTauMem fun j => ?_
      have h0 := hTauEq j
      simp only [hP _ (γ j) τ, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (modular_denom_ne_zero _ _))
    exact fun i => congrFun hPZero i
  intro hInj
  exact hinj (((hInj.mono hsub).union hN).mono (Set.subset_sdiff_union _ _))

end ArithmeticResults
