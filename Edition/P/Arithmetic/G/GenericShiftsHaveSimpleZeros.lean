/- Reading edition
Under a regularity hypothesis, shows that for a transcendental function x, all but
finitely many constants a give x − a only simple zeros at every place.
-/

import P.Arithmetic.E.ExactValuationPointLemmas

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V coordinateData.V.DivisorTheory IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F]

theorem eventually_ord_shift_eq_one (hH : Pipeline.FiberCardinalityBoundWithEventualEquality) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : Place2 k F, P.1 (x - algebraMap k F a) < 1 → P.ord2 (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have hSubTranscendental : Transcendental k (x - algebraMap k F a) := (sub_constant (IsTranscendentalParameter.mk hx) a).tr
  have hSubNeZero : x - algebraMap k F a ≠ 0 := fun e => hSubTranscendental (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : Place2 k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((finite_valuation_ne_one3 x0).subset fun P h => ne_of_gt h).union (finite_evaluation_fibers hx T.finite_toSet)
  have hZ' : ∀ P : Place2 k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.ev_eq_of_residue, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.ev_eq_zero_of_one_lt c)
    simpa [e] using P.valuation_sub_ev_lt_one this
  set Z := (principalDivisorOfFunction k (x - algebraMap k F a))⁺.support
  have hMemZ : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, principal_divisor_apply, Finsupp.zero_apply,
      ← P.order_pos_iff_valuation_lt_one hSubNeZero]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, hMemZ, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [hMemZ, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.ev_eq_zero_of_one_lt h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have hCardZ : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.ord2 (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have hSubMem : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [finrank_adjoin_eq_of_mutual_mem m1 hSubMem, ← degree_zero_divisor_eq_finrank hSubTranscendental]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, principal_divisor_apply, Finsupp.zero_apply]
    have := (P.order_pos_iff_valuation_lt_one hSubNeZero).2 ((hMemZ P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.ord2 (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, hCardZ, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.order_pos_iff_valuation_lt_one hSubNeZero).2 ((hMemZ Q).1 hQ); omega).1 h1 P ((hMemZ P).2 hP)
  omega

end ArithmeticCore.Pipeline.NodalParameterChange
