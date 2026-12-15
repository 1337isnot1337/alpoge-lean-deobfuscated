/- Reading edition
Compares two reduction models of the same function field related by a permutation, using
the ground axioms and local ring existence to transfer the conclusion from one model to
the other.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem model_comparison_of_permutation : ComponentMatchingStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' π hπ
  have hV := hM.toIsReductionModel
  have hW := hM'.toIsReductionModel
  have A : ∀ i, ∃ φ : S.K i ≃ₐ[L] S'.K (π i), ∀ f, M.v i f ≤ 1 → M'.red (π i) f = φ (M.red i f) := by
    intro i
    choose g g1 g2 using hV.evaluate3 i
    have le : ∀ {f}, M.v i f ≤ 1 → M'.v (π i) f ≤ 1 := fun h => hπ i ▸ h
    have wd : ∀ f, M.v i f ≤ 1 → M'.red (π i) (g (M.red i f)) = M'.red (π i) f := fun f hf =>
      (hW.red_eq_red_iff (le (g1 _)) (le hf)).mpr (hπ i ▸ (hV.red_eq_red_iff (g1 _) hf).mp (g2 _))
    have hRedAlgebraMap : ∀ c, M'.red (π i) (g (algebraMap L _ c)) = algebraMap L _ c := fun c => by
      rw [← hV.chartRegular, wd _ ((hV.ext i _).le.trans (b.valuation_algebra_map_le_one12 c)), hW.chartRegular]
    let ψ : S.K i →ₐ[L] S'.K (π i) :=
      { toFun := fun y => M'.red (π i) (g y)
        map_one' := by simpa using hRedAlgebraMap 1
        map_zero' := by simpa using hRedAlgebraMap 0
        map_mul' := fun y y' => by
          rw [← hW.addLe _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.val_mul_le_one2 (g1 y) (g1 y')),
            hV.addLe _ _ _ (g1 y) (g1 y'), g2, g2]
        map_add' := fun y y' => by
          rw [← hW.mulLe _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.val_add_le_one2 (g1 y) (g1 y')),
            hV.mulLe _ _ _ (g1 y) (g1 y'), g2, g2]
        commutes' := hRedAlgebraMap }
    refine ⟨.ofBijective ψ ⟨ψ.toRingHom.injective, fun y => ?_⟩, fun f hf => (wd f hf).symm⟩
    obtain ⟨f, hf, rfl⟩ := hW.evaluate3 _ y
    exact ⟨M.red i f, wd f (hπ i ▸ hf)⟩
  choose φ hφ using A
  refine ⟨⟨π, φ⟩, rfl, hφ, .ofBijective _ ((K.skel L S).2.2.2.2.2.2 S' ⟨π, φ⟩).1, rfl,
    fun β => ⟨hπ β.1, fun f hf => ?_⟩⟩
  have := G.saturated_of_lift_base.inertiaBase _ _ _ ⟨(φ β.1).toRingEquiv, .refl L, (φ β.1).commutes⟩ β.2 (M.red β.1 f)
  exact ⟨(congrArg _ (hφ β.1 f hf)).trans this.1, (congrArg _ (hφ β.1 f hf)).trans this.2⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
