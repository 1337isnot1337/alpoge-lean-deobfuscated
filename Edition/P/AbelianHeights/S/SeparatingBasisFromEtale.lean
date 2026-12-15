/- Reading edition
Proves that an étale presentation of a transcendence basis yields the required separating
structure by adjoining a primitive element and checking the resulting extension
properties.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.C.CompositumValuationFractions
public import P.AbelianHeights.D.DiscreteValuationExtensionData

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open IntermediateField

public theorem separating_basis_from_etale : UnitBallGenerationStep := by
  classical
  intro K _ F _ _ s v
  refine ⟨valuation_extension_of_frame_condition, fun g ⟨T, h⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h.etale
  let E := adjoin AlgebraicNumbers3 (Set.range T)
  let t : Fin g → E := fun i => ⟨T i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin AlgebraicNumbers3 (Set.range t) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ev (P : MvPolynomial (Fin g) AlgebraicNumbers3) : algebraMap E F (MvPolynomial.aeval t P) = MvPolynomial.aeval T P :=
    (MvPolynomial.aeval_algebraMap_apply F t P).symm
  obtain ⟨pl, fr⟩ := K.dual_degree_input AlgebraicNumbers3 E g t s s.v (v.comap (algebraMap E F)) (K.dual_core_input s).1 top fun P => by
    rw [← h.auxiliaryValue2 P, Valuation.comap_apply, ev]
  refine ⟨insert y (Finset.univ.image T), fun x hx => ?_, fun x _ hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · exact Compositum2.valuation_le_one_of_monic_root2 v (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.frame.mem i
  obtain ⟨a, b, hab, hb, e⟩ := (K.dual_height_input E F s v y pl hy).2 x hx
  refine Compositum2.fraction_repr_of_polynomial_repr v _ (fun z hz => ?_) (Subring.subset_closure (.inl (by simp)))
    (fun i => (hab i).1) (fun i => (hab i).2) hb e
  have mem : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3, (∀ d, s.v (P.coeff d) ≤ 1) → MvPolynomial.aeval T P ∈ Subring.closure
      ((insert y (Finset.univ.image T) : Finset F) ∪ algebraMap AlgebraicNumbers3 F '' {c | s.v c ≤ 1}) := fun P hP => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (Subring.subset_closure (.inr ⟨_, hP d, rfl⟩))
      (prod_mem fun i _ => pow_mem (Subring.subset_closure (.inl (by simp))) _)
  obtain ⟨P, Q, c, u, e'⟩ := fr z hz
  exact ⟨_, mem P fun d => (c d).1, _, mem Q fun d => (c d).2, ev Q ▸ u, by rw [← ev, ← ev, ← map_mul, e']⟩

end ArithmeticCore.AbelianHeights2.Semistable2
