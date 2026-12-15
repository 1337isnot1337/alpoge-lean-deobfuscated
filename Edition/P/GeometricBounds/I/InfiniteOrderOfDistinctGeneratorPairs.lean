/- Reading edition
Uses uniqueness of reduced words to prove that the product of two distinct involutory
generators has infinite order and applies this to closed edge data.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

section
variable {d : ℕ}

private def alternatingWord (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma alternatingWord_reduced {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    IsReducedWord (alternatingWord p q k) ∧ IsReducedWord (q :: alternatingWord p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : alternatingWord p q (k + 1) = p :: q :: alternatingWord p q k := by
      simp [alternatingWord, List.replicate_succ]
    have h1 : IsReducedWord (p :: q :: alternatingWord p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma eval_alternatingWord (p q : Fin d) (k : ℕ) :
    wordProduct2 (alternatingWord p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [alternatingWord, wordProduct2]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [alternatingWord, wordProduct2, List.replicate_succ, mul_assoc]

private lemma gen_mul_gen_not_isOfFinOrder (hRankOne3 : UniqueNormalization) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, hkEq⟩
  have hl := (hRankOne3 d 1).unique ⟨(alternatingWord_reduced h k).1, (eval_alternatingWord p q k).trans hkEq⟩
    ⟨List.IsChain.nil, by simp [wordProduct2]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [alternatingWord, List.replicate_succ] at hl

end

theorem closed_pair_consequence : TwoLoopsStep := by
  intro hAux d V _ _ ε S v p hp q hq hpq hεp hEpsBound schemeCriterion
  have W := hAux.hNormal2 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → walkEndpoint ε v (gen i) = v ∧ exists_conjugating ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [Monodromy.edgeSwap]
  set x : Order.InvolutionGroup (d + 2) := gen p * gen q with hx
  have hxv : walkEndpoint ε v x = v ∧ exists_conjugating ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q hEpsBound).1, (hgen q hEpsBound).2]
    exact ⟨rfl, rfl⟩
  have hPowFixed : ∀ k : ℕ, walkEndpoint ε v (x ^ k) = v ∧ exists_conjugating ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ sub2 S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := schemeCriterion
  have hProjEq : walkEndpoint ε v (subsetWord S ^ N) = v := by
    rw [← (W.2.2.2.2 (subsetWord S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.InvolutionGroup (d + 2) := fun n => exists_conjugating ε v (subsetWord S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (subsetWord S ^ N)).1 _).2, hN1, hProjEq, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬NotInPowerOrbit ε S v (x ^ k) := fun hoff =>
      ((hAux.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [NotInPowerOrbit, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (hPowFixed k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (gen_mul_gen_not_isOfFinOrder hAux.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
