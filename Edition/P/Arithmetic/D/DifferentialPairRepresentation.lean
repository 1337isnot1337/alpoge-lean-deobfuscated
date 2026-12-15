/- Reading edition
Uses local frames and wedge evaluation to represent the parameters and coefficients of
independent regular pluriform powers in an embedded field with dual derivations.
-/

import P.Arithmetic.A.AlgebraicityViaValuationRings
import P.Arithmetic.R.RegularCoefficientIntegrality
import P.Arithmetic.R.RationalBaseForAlgebraicFrames

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 RegularIntegrality

theorem pair_representation_of_frame_and_wedge : PairDescentOfMaximalLogJacobian := by
  intro hFirstAux hSecondAux k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : power2 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, power2 k m τ (f i.succ) = g i • power2 k m τ (f 0) := hgf
  set W : PluriForm2 k K p m := PiTensorProduct.tprod K fun _ => wedgeD2 k p τ with hW
  have hLinearForm : ∀ y, power2 k m τ y = y • W := fun _ => rfl
  have hWNe : W ≠ 0 := fun h => h0 (by rw [hLinearForm, h, smul_zero])
  have hfZeroNe : f 0 ≠ 0 := fun h => h0 (by rw [hLinearForm, h, zero_smul])
  have hfSucc : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [hLinearForm, hLinearForm, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hWNe)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases hfZeroNe (fun j => ?_) i
    rw [hfSucc j]
    exact mul_ne_zero (hg.ne_zero j) hfZeroNe
  have hgEq : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [hfSucc i, mul_div_cancel_right₀ _ hfZeroNe]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have hfAlg : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := is_algebraic_of_mem_all_valuation_subrings3 (⊥ : IntermediateField k K) (f i) fun O hO =>
        mem_of_regular_coeff_level_zero Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [hgEq]
      exact div_mem (hfAlg _) (hfAlg _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (hSecondAux k K p).1 τ fun h => hWNe ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    is_algebraic_of_mem_all_valuation_subrings3 _ (f i) fun O hO =>
      mem_of_regular_coeff hFirstAux hSecondAux Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact exists_level_downward_closed_model hFirstAux τ f hτ hf hfne

end ArithmeticCore.ImportedLogarithmicSpecialAck
