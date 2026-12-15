/- Reading edition
Shows that adapted coordinates and base scalars belong to the valuation ring and that
replacing the distinguished coordinate by a nonzero element of valuation below one
preserves adaptedness.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.V.ValuationLogDerivativeBounds
import P.AdditionalResults.A.AdaptedBasesAndDiscreteValuations

set_option autoImplicit false
namespace UniformBounds2.AdaptedBasisBounds
open MvPolynomial Set IntermediateField

theorem teichScale (k : Type) [Field k] [CharZero k] : DerivationHeights.Frame2.J.TM k := by
  intro L Γ K _ _ _ _ _ _ v θ o h c hc
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact DerivationHeights.Val.pairModel_property (D := fun _ : Unit => θ) (O := v.valuationSubring)
    (N := { carrier := {f | f () ∈ v.valuationSubring}
            add_mem' := fun a b => v.valuationSubring.add_mem _ _ a b
            zero_mem' := v.valuationSubring.zero_mem
            smul_mem' := fun c _ h => v.valuationSubring.mul_mem _ _ c.2 h })
    (fun m => by simpa using o (m : k)⁻¹) h hc

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ}

omit [Fintype σ] [DecidableEq σ] in
theorem scaleParameter (d : IsValuationAdaptedBasis k O u i) (P : MvPolynomial {j // j ≠ i} k) (n : P ≠ 0) : O.valuation (aeval (fun j => u j.1) P) = 1 := by
  have h := d.2.2 (rename Subtype.val P) (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm)))
    fun m => by
      obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
      exact j.2 e
  rwa [aeval_rename] at h

omit [Fintype σ] [DecidableEq σ] in
theorem algebraMap_mem_center (d : IsValuationAdaptedBasis k O u i) (c : k) : algebraMap k K c ∈ O := by
  by_cases n : c = 0
  · rw [n, map_zero]
    exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation (aeval_C _ c)).symm.trans (scaleParameter d (C c) (C_ne_zero.2 n))).le

omit [Fintype σ] [DecidableEq σ] in
theorem mem_hom_iff_intertwines (d : IsValuationAdaptedBasis k O u i) (j : σ) : u j ∈ O := by
  rw [← O.valuation_le_one_iff]
  by_cases n : j = i
  · rw [n]
    exact d.2.1.le
  · have h := scaleParameter d (X ⟨j, n⟩) (X_ne_zero _)
    rw [aeval_X] at h
    exact h.le

theorem update_transcendence_coordinate (d : IsValuationAdaptedBasis k O u i) {π : K} (z : π ≠ 0) (p : O.valuation π < 1) : IsValuationAdaptedBasis k O (Function.update u i π) i := by
  have p' : O.valuation (Function.update u i π i) < 1 := by rwa [Function.update_self]
  have e : (fun j : {j // j ≠ i} => Function.update u i π j.1) = fun j => u j.1 := funext fun j => Function.update_of_ne j.2 _ _
  refine ⟨(algebraicIndependent_of_valuation_lt_one (i := i) (algebraMap_mem_center d) (fun j => ?_) (by rwa [Function.update_self]) p' (by rw [e]; exact scaleParameter d)).isTranscendenceBasis_of_trdeg_le_of_finite
    d.1.cardinalMk_eq_trdeg.ge, p', fun P n v => Eq.trans (congrArg _ ?_) (d.2.2 P n v)⟩
  · by_cases n : j = i
    · rw [n]
      exact (O.valuation_le_one_iff _).1 p'.le
    · rw [Function.update_of_ne n]
      exact mem_hom_iff_intertwines d j
  · rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl

theorem dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties := by
  intro k K _ _ _ _ fg σ _ _ O u i d
  have fin : ∀ t ≠ 0, O.valuation t < 1 → {γ | O.valuation t < γ ∧ γ ≤ 1}.Finite := fun t z p => by
    have d' := update_transcendence_coordinate d z p
    obtain ⟨n, h⟩ := dim fg d'.1 (algebraMap_mem_center d') (mem_hom_iff_intertwines d') i
    have f := finite_values_between_of_relations (map_zero _) (scaleParameter d') h
    rwa [Function.update_self] at f
  have z := d.1.1.ne_zero i
  refine ⟨⟨isDVR_of_finite_value_intervals fin z d.2.1, algebraMap_mem_center d⟩, mem_hom_iff_intertwines d, ?_, fun π h => update_transcendence_coordinate d h.1 h.2.1, fun D f y => ?_, fun S _ _ φ w s l c hw => ?_⟩
  · obtain ⟨π, h, g⟩ := hMax2 fin {a | O.valuation a < 1} (fun a h => (O.valuation_le_one_iff a).1 (le_of_lt h)) d.2.1 z
    refine ⟨π, fun n => z ?_, h, g⟩
    have l := g _ d.2.1
    rwa [n, map_zero, le_zero_iff, _root_.map_eq_zero] at l
  · have := d.1.isAlgebraic_field
    have h := DerivationHeights.Frame2.J.jacobian_val_bound_of_transcendence (teichScale k) O.valuation f.dual d.1.1 (fun c => (O.valuation_le_one_iff _).2 (algebraMap_mem_center d c)) d.2.1 (scaleParameter d) y
    exact ⟨h.1, fun m => h.2 fun j => (O.valuation_le_one_iff _).2 (m j)⟩
  · obtain ⟨n, h⟩ := dim fg d.1 (algebraMap_mem_center d) (mem_hom_iff_intertwines d) i
    exact residue_fg_and_isTranscendenceBasis (scaleParameter d) (fun x m => (h x m).imp fun R r => ⟨r.1, r.2.trans_lt d.2.1⟩) φ w s l c hw

end UniformBounds2.AdaptedBasisBounds
