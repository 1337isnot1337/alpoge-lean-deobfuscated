/- Reading edition
Shows twisted branch coordinates have value one and are nonzero, bounds their valuations
by branch ideal elements, and builds common approximants proving separation by points.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.B.BranchParameterSignLemmas
import P.SurfaceInequalities.P.PairedPlaceLocalMembership
import P.SurfaceInequalities.E.ExpressionBoundExistenceProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open ExpressionBoundExistence (signedParameter)

namespace BranchValuationAndApproximation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
  {P : Finset S.ComponentPlace} {t : Ω} {b : NormalizedPlace L t} {ε : F} {β : S.ComponentPlace} {V : ValuationSubring F}

theorem value_branch_ideal_eq_one (hM : IsPreModel b.1 M) (hP : P ⊆ S.nodeSupport2) (hε : ε = 1 ∨ ε = -1) (β : S.ComponentPlace) :
    M.v β.1 (signedParameter M P ε β) = 1 := by
  unfold signedParameter
  split_ifs with h
  exacts [SignedParameterGeneratorBounds.valuation_par_add_sign_eq_one hM (SignedParameterGeneratorBounds.mem_paired_of_mem_both hP h) hε, map_one _]

theorem value_twisted_coords_eq_one (hM : IsPreModel b.1 M) (β : S.ComponentPlace) : M.v β.1 (selectedParameter M P β) = 1 := by
  unfold selectedParameter
  split_ifs
  exacts [SignedParameterGeneratorBounds.valuation_par_eq_one hM β, map_one _]

theorem twisted_coords_ne_zero (hM : IsPreModel b.1 M) (β : S.ComponentPlace) : selectedParameter M P β ≠ 0 := fun h => by simpa [h] using value_twisted_coords_eq_one (P := P) hM β

theorem branch_div_twisted_mem (hM : IsPreModel b.1 M) (hε : ε = 1 ∨ ε = -1) (h : DominatesBranchChart M P β V) : signedParameter M P ε β / selectedParameter M P β ∈ V := by
  have h0 := twisted_coords_ne_zero (P := P) hM β
  have h1 := h.2
  simp only [signedParameter, selectedParameter, SignedParameterGeneratorBounds.mem_both_swap_iff] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (SignedParameterGeneratorBounds.sign_mem_localRing M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem zero_mem5 : 0 ∈ M.CoordPolynomial β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : IsCurveFunctionField Ω F]

theorem finite_poles2 (k : GaloisBasis) (a : F) : {x : Place5 Ω F | ¬x.OrderAtLeast3 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.saturated_of_lift_base.finiteSupport2 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem twisted_valuation_le_max_branch (k : GaloisBasis) (hM : IsPreModel b.1 M) (h : DominatesBranchChart M P β V) :
    V.valuation (selectedParameter M P β) ≤ max (V.valuation (signedParameter M P 1 β)) (V.valuation (signedParameter M P (-1) β)) := by
  have := hF.charZero3
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero _,
      (hM.ext _ _).trans_le (b.valuation_algebra_map_le_one12 _), (hM.ext _ _).trans_le (b.valuation_algebra_map_le_one12 _)⟩
  have e : selectedParameter M P β = 2⁻¹ * (signedParameter M P 1 β + signedParameter M P (-1) β) := by
    unfold selectedParameter signedParameter
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem pair2 (o : AuxiliaryHypotheses) (hB : FunctionFieldBase L t) (hM : IsPreModel b.1 M) (G : S.ComponentPlace → F) (k : S.ComponentPlace → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → CompatibleLocalGenerators M (fun β => G β * signedParameter M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < componentDegree M (fun β => G β * signedParameter M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ integralSections M fun β => G β * signedParameter M P ε β ^ k β) ∧
      ∀ β V, DominatesBranchChart M P β V → J.sup V.valuation = V.valuation (G β * selectedParameter M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.nonempty_frame3 (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (signedParameter M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (valuation_le_iff_div_mem5 V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((valuation_le_iff_div_mem5 V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (valuation_le_iff_div_mem5 V (twisted_coords_ne_zero hM β)).2 (branch_div_twisted_mem (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (twisted_valuation_le_max_branch o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem exists_common_approximant (o : AuxiliaryHypotheses) (hB : FunctionFieldBase L t) (hM : IsPreModel b.1 M) (hP : P ⊆ S.nodeSupport2) {G : S.ComponentPlace → F} {k : S.ComponentPlace → ℕ}
    (hR : SignedTwistDegreeBounds M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.ComponentPlace → F) (a : F) (h1 : ∀ β, h (S.other4 β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : Place5 Ω F | ¬x.OrderAtLeast3 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, DominatesBranchChart M P β V → (φ - h β) / (G β * selectedParameter M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.nonempty_frame3 (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (signedParameter M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [value_branch_ideal_eq_one hM hP hε]) (ChartSolutionExistence.valuation_gen_le_componentSize g1 β))
  obtain ⟨φ, hφ⟩ := o.projectiveIndex.exists_common_approximant L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using zero_mem5) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (branch_div_twisted_mem hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end BranchValuationAndApproximation

theorem separated_by_points_proof : SeparatedByPointsStep := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(BranchValuationAndApproximation.pair2 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    BranchValuationAndApproximation.exists_common_approximant o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.mapEq, or_comm]) (fun β => ?_)
      ((BranchValuationAndApproximation.finite_poles2 o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.other4 β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
