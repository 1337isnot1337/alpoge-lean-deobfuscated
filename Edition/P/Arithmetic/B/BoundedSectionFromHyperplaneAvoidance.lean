/- Reading edition
Notes that expansion coefficients at a place are linear functionals and proves the
hyperplane avoidance step yields a bounded factorization from residue and reduction data.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem InjectiveSectionSelection.exists_linear_map_eq_laurent_coeff (cl : FunctionFieldInputs) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place5 k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.laurentCoeff P.uniformizer5 N f := by
  obtain ⟨φ, hφ, -⟩ := cl.latticeCount k F P P.uniformizer5 (P.order_uniformizer cl.valNeZero)
  have e : ∀ f, (φ f).coeff N = P.laurentCoeff P.uniformizer5 N f := fun f => by
    have h : (Function.support fun i => P.laurentCoeff P.uniformizer5 i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.order3 f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, Place5.laurentExpansion, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem section_selection_of_inputs : SectionSelectionOfInputs := by
  intro cl hm hH hR hInput L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.ComponentPlace) (N : ℤ) => InjectiveSectionSelection.exists_linear_map_eq_laurent_coeff cl β.2 N
  have : Finite {p : S.ComponentPlace × ℕ // p.1 ∈ S.positiveDegreeBranches ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.positiveDegreeBranches ×ˢ Finset.range (S.positiveDegreeBranches.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, hPhiSpec⟩ := hH L (∀ i, S.K i) {p : S.ComponentPlace × ℕ // p.1 ∈ S.positiveDegreeBranches ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.reduceQuotientByDerivPow X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := hInput L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.map_inl3 L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((valuation_coeff_le_norm_sum2 on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (norm_frame_eq_one on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => hPhiSpec p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact hPhiSpec p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end ArithmeticCore.ValuedFunctionFields.riemannRoch
