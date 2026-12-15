/- Reading edition
Combines tensor ring hom maps, first cost bounds, interleaving, Gram data and root
membership facts to establish a further implication in the local concentration chain for
valued function fields.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

theorem stage_bound_of_combined_inputs : ReducedTraceLiftStep := by
  intro tensorMapHom firstCost progression reduceQuotientByDerivPow interleave gram channelSide memRootsMap L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := progression L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := interleave L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := reduceQuotientByDerivPow L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := firstCost L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.finite_poles2, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → IsPrincipalPartFamily X n x (centeredParameter2 M x) e ∧ (∀ j i, M.differentialNorm X n i (e j) ≤ 1) ∧
      IsReducedDualBasis S n (M.sp x) (reducedParameter M) fun j => M.reduceQuotientByDerivPow X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := gram L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (tensorMapHom Ω F X n).2 d a D _ N e r q ha.lift ha.finite_poles2 (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := memRootsMap L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (channelSide L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.nodeSupport2, ρ β = 2 * ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β := by
    have : ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) (S.other4 β) = ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β := by
      have mem : ∀ β ∈ S.nodeSupport2, S.other4 β ∈ S.nodeSupport2 := fun β hβ => by
        simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.mapEq] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.other4 S.other4 mem mem (fun β _ => S.mapEq β) (fun β _ => S.mapEq β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end ArithmeticCore.ValuedFunctionFields.Conjugation
