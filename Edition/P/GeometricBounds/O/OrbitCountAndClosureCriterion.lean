/- Reading edition
Proves permutation-action and cocycle identities for ordered generator products, bounds
vertex cardinality by generator and orbit counts, and establishes the closure criterion at
equality.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly
import P.GeometricBounds.P.PermutationCycleMergingAndSums
import P.GeometricBounds.C.ClosedCycleTraceLengthFormula

open Equiv Equiv.Perm Function

namespace ArithmeticCore.MilnorWood2.Monodromy
open _root_.ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.PermutationCycles
  ArithmeticCore.MilnorWood2.Monodromy.Braid.cycleCountClosedIff.ClosedCycleLengths

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem act_mul3 (v : V) (g h : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem act_one3 (v : V) : walkEndpoint ε v 1 = v := (hW d V ε v).2.1

private theorem cocycle_one (v : V) : exists_conjugating ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem act_gen (v : V) (i : Fin (d + 2)) : walkEndpoint ε v (gen i) = edgeSwap (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem cocycle_gen (v : V) (i : Fin (d + 2)) : exists_conjugating ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def actPerm (g : Order.InvolutionGroup (d + 2)) : Perm V where
  toFun v := walkEndpoint ε v g
  invFun v := walkEndpoint ε v g⁻¹
  left_inv v := by
    change walkEndpoint ε (walkEndpoint ε v g) g⁻¹ = v
    rw [← act_mul3 hW, mul_inv_cancel, act_one3 hW]
  right_inv v := by
    change walkEndpoint ε (walkEndpoint ε v g⁻¹) g = v
    rw [← act_mul3 hW, inv_mul_cancel, act_one3 hW]

private theorem actPerm_apply (g : Order.InvolutionGroup (d + 2)) (v : V) : actPerm hW ε g v = walkEndpoint ε v g := rfl

private theorem cocycle_eq_coboundary_of_mem_sub (S : Finset (Fin (d + 2))) (ρ : V → Order.InvolutionGroup (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, exists_conjugating ε v (gen i) = (ρ v)⁻¹ * ρ (walkEndpoint ε v (gen i))) :
    ∀ g ∈ sub2 S, ∀ v, exists_conjugating ε v g = (ρ v)⁻¹ * ρ (walkEndpoint ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [cocycle_one hW, act_one3 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [cocycle_mul hW, act_mul3 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : walkEndpoint ε (walkEndpoint ε v x⁻¹) x = v := by rw [← act_mul3 hW, inv_mul_cancel, act_one3 hW]
    have h2 := cocycle_mul hW ε v x⁻¹ x
    rw [inv_mul_cancel, cocycle_one hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem gen_mul_self {n : ℕ} (i : Fin n) : (gen i : Order.InvolutionGroup n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem gen_inv {n : ℕ} (i : Fin n) : (gen i : Order.InvolutionGroup n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem reflect_mk {V : Type} [DecidableEq V] (x y : V) : edgeSwap s(x, y) = swap x y := rfl

private theorem orderedProd_mem_sub {n : ℕ} (S : Finset (Fin n)) : subsetWord S ∈ sub2 S := by
  unfold subsetWord wordProduct2 sub2
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem orderedProd_empty {n : ℕ} : subsetWord (∅ : Finset (Fin n)) = 1 := by
  simp [subsetWord, wordProduct2]

private theorem orderedProd_insert_of_gt {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    subsetWord (insert a S) = subsetWord S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [subsetWord, hl, wordProduct2, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)

private def Good (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.InvolutionGroup (d + 2), ∀ i ∈ S, ∀ v, exists_conjugating ε v (gen i) = (ρ v)⁻¹ * ρ (walkEndpoint ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (actPerm hW ε (subsetWord S)).SameCycle v (walkEndpoint ε v (gen i))

private theorem orbitCount_eq_cycleCount (S : Finset (Fin (d + 2))) : coxeterCycleCount ε S = cycleCount (actPerm hW ε (subsetWord S)) := by
  unfold coxeterCycleCount
  exact card_step_quot_eq_cycleCount (actPerm hW ε (subsetWord S))

private theorem actPerm_orderedProd_insert (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : actPerm hW ε (subsetWord (insert a S)) = swap x y * actPerm hW ε (subsetWord S) := by
  ext v
  rw [Perm.mul_apply, actPerm_apply, actPerm_apply, orderedProd_insert_of_gt a S h, act_mul3 hW, act_gen hW, hxy,
    reflect_mk]

private theorem closed_of_coboundary_and_sameCycle (S : Finset (Fin (d + 2))) (hG : Good hW ε S) (v : V) : IsPeriodic2 ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : subsetWord S ^ (Fintype.card V).factorial ∈ sub2 S := Subgroup.pow_mem _ (orderedProd_mem_sub S) _
  rw [cocycle_eq_coboundary_of_mem_sub hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (subsetWord S)).2.2.2.2.1, inv_mul_cancel]

private theorem card_le_add_orbitCount_and_eq (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + coxeterCycleCount ε S ∧ (S.card + coxeterCycleCount ε S = Fintype.card V → Good hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : actPerm hW ε (subsetWord ∅) = 1 := by
      ext v
      rw [actPerm_apply, orderedProd_empty, act_one3 hW, Perm.one_apply]
    rw [orbitCount_eq_cycleCount hW, h1, cycleCount_one]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have hxNeY : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := actPerm_orderedProd_insert hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, orbitCount_eq_cycleCount hW, hP]
    rw [orbitCount_eq_cycleCount hW] at ih
    set τ := actPerm hW ε (subsetWord S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := cycleCount_swap_mul_add_one (not_sameCycle_swap_mul_of_sameCycle hxNeY h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := cycleCount_swap_mul_add_one h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, walkEndpoint ε v (gen a) = swap x y v := fun v => by rw [act_gen hW, hxy', reflect_mk]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [cocycle_gen hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, gen_inv]
          · have hvNotMem : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right hvNotMem, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (walkEndpoint ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact sameCycle_swap_mul_of_distinct_cycles h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (sameCycle_swap_mul_of_distinct_cycles h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact sameCycle_of_merge_cycles h (hcomp i hi v)

end Induction

theorem closed_iff_orbitCount_eq : traceLengthsImpliesCycleCriterion := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact closed_of_coboundary_and_sameCycle hW ε S ((card_le_add_orbitCount_and_eq hW ε hε S).2 h)
  · intro hWProp
    set σ := actPerm hW ε (subsetWord S) with hσ
    have key := sum_eq_mul_cycleCount σ
      (fun v => ((normalFormWord (exists_conjugating ε v (subsetWord S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := sum_trace_length_closed_cycle hN hB hW hC ε hε S v (hWProp v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => walkEndpoint ε w (subsetWord S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [orbitCount_eq_cycleCount hW, ← hσ]
    have hsum' : ∑ v : V, ((normalFormWord (exists_conjugating ε v (subsetWord S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end ArithmeticCore.MilnorWood2.Monodromy
