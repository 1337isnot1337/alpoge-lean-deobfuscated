/- Reading edition
Proves the gap change statement from basis reduction, using a reduction model hypothesis
and valuation order data on the function field towers.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem gap_change_from_basis_reduction : GapChangeCriterionOfInputs := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.toIsReductionModel
  have hSigmaSpec := fun x f => (hC.inertiaBase _ _ _ j x f).1
  have hSigmaSmul : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : Place5 Ω F') a, (x.mapPlace j).OrderAtLeast3 0 (j.σ a) ↔ x.OrderAtLeast3 0 a := fun x a => by
    rw [Place5.OrderAtLeast3, Place5.OrderAtLeast3, hSigmaSpec, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).CoordPolynomial β ↔ j.σ a ∈ M.CoordPolynomial β := fun β a => and_congr_left'
    ⟨fun h => (Place5.transport_bijective j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.mulLe i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.addLe i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.chartRegular i c),
    fun i f => hV.regularMem i _, fun i y => j.σ.surjective.exists.mp (hV.evaluate3 i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (hSigmaSmul c a ▸ h) (hSigmaSmul c' a ▸ h')
    rw [← hSigmaSmul, ← hSigmaSmul, ← finsum_comp _ (Place5.transport_bijective j)] at this
    simp only [hSigmaSpec] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
