/- Reading edition
Combines a fiber input with pairing preservation and twisted tensor span results to
establish the fiber differential bound statement.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.G.GenericPointAndTensorSpecialization
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.FiberDifferentialBounds.S
open Set TensorProduct MvPolynomial IntermediateField UniformPoints2.S
theorem fiber_bound_of_compatible_tensor_coordinates (specialization_bound_of_inputs : UniformPoints2.S.generalTypeSpecializes) (adjoinBound : UniformBounds2.GeneralTypeSubfieldsDescend) (toTensor2 : UniformBounds2.BaseChangeProperties2) : UniformPoints2.S.generalTypeFiberUnique := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w fg ir hR
  rintro _ ⟨p, ⟨mp, bp, hpProp, ap, dp, gp⟩, rfl⟩
  obtain ⟨F, _, _, η, hEtaGeneric, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := toTensor2.2 k L fg F
  have ld := (toTensor2.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have hEtaVanishIff (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : tensorEval2 (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, tensor_eval_tmul]
  have e2 (o) : tensorEval2 (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, tensor_eval_tmul]
  have hwRatio (q : π → k) : w q = fun o => tensorEval2 (aeval q) (.id k L) (a (some o)) / tensorEval2 (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, hwRatioEta⟩ : ∃ w' : Option σ → L', (w' = mem_roots_map_of_eval_eq_zero (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => tensorEval2 (aeval η) j (a (some o)) / tensorEval2 (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : PolynomiallyIndependentCoefficients k (w q ∘ some) c) : PolynomiallyIndependentCoefficients F (w' ∘ some) (j ∘ c) := by
    rw [hwRatio] at h
    rw [hwRatioEta]
    exact polynomial_independence_lift_of_ratios ld hEtaVanishIff ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := poly_indep_one_iff_algebraic_indep.1 (by simpa [Function.comp_def] using r p mp bp (poly_indep_one_iff_algebraic_indep.2 ap))
  have hMapRNeZero : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => hpProp (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [hwRatioEta]
    refine rel ld hEtaVanishIff ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← hwRatio]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := degree4 a' hMapRNeZero z
  replace d : lastGeneratorDegree F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := adjoinBound k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact specialization_bound_of_inputs k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (hEtaGeneric c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => hMapRNeZero (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (hEvalNe62 : map (eval q) R ≠ 0) (hIndep95 : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ lastGeneratorDegree k (w q)) : adjoin k (range (w q)) = C :=
    eq (degree4 hIndep95 hEvalNe62 (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [hwRatioEta] at this
      rw [hwRatio]
      exact mem_hom_iff_intertwines ld hEtaVanishIff ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) hEtaGeneric this) fun ν _ c hcSpec h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (hcSpec n)))) (linear_indep_of_poly_indep (r q m n (poly_indep_of_linear_indep hIndep95 h)))).trans (d.trans dq)
  rintro _ ⟨q, ⟨hqMem, hqProp, hEvalNe62, hIndep95, dq, -⟩, rfl⟩
  exact (key p mp bp hpProp ap dp).trans (key q hqMem hqProp hEvalNe62 hIndep95 dq).symm
end UniformPoints2.FiberDifferentialBounds.S
