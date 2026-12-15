/- Reading edition
Extends agreement on transformed generators to all words and analyzes reflections and
conjugated generators to recover compatibility of edge labelings.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open _root_.ArithmeticCore.MilnorWood2.Order _root_.ArithmeticCore.MilnorWood2.Monodromy Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma act_eq_of_aut_gen_eq (hW : wordActionLaws) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.InvolutionGroup (d + 2)))
    (h : ∀ v i, walkEndpoint ε v (φ (gen i)) = walkEndpoint ε' v (φ (gen i))) (v : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v g = walkEndpoint ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.InvolutionGroup (d + 2)),
      walkEndpoint η w (x * y) = walkEndpoint η (walkEndpoint η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hSquareOne : ∀ (η : Fin (d + 2) → Sym2 V) w, walkEndpoint η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, hSquareOne, hSquareOne]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc walkEndpoint ε v (φ x)⁻¹ = walkEndpoint ε' (walkEndpoint ε' (walkEndpoint ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, hSquareOne]
      _ = walkEndpoint ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, hSquareOne]

omit [Fintype V] in
private lemma reflect_eq_self_of_not_mem2 {e : Sym2 V} {x : V} (hx : x ∉ e) : edgeSwap e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma reflect_eq_one_of_diag {e : Sym2 V} (h : e.IsDiag) : edgeSwap e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma diag_of_reflect_eq_one {e : Sym2 V} (h : edgeSwap e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma eq_diag_of_mem_diag {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma eq_of_reflect_eq_of_not_diag (hC : ConjugacyGroupoidLaws) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : edgeSwap e' = edgeSwap e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma act_conj_gen_of_reflect_fixed (hW : wordActionLaws) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.InvolutionGroup (d + 2)) (k : Fin (d + 2)) (hx : edgeSwap (η k) (walkEndpoint η v c⁻¹) = walkEndpoint η v c⁻¹) :
    walkEndpoint η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.InvolutionGroup (d + 2)), walkEndpoint η w (x * y) = walkEndpoint η (walkEndpoint η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma retract_conj_gen_of_not_mem (hW : wordActionLaws) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.InvolutionGroup (d + 2)) (k : Fin (d + 2)) (hx : walkEndpoint η v c⁻¹ ∉ η k) :
    exists_conjugating η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.InvolutionGroup (d + 2)),
      exists_conjugating η w (x * y) = exists_conjugating η w x * exists_conjugating η (walkEndpoint η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have hPointMul : ∀ w (x y : Order.InvolutionGroup (d + 2)), walkEndpoint η w (x * y) = walkEndpoint η (walkEndpoint η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (walkEndpoint η v c⁻¹)).2.2.2.1 k
  have h1 : exists_conjugating η (walkEndpoint η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    reflect_eq_self_of_not_mem2 hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem lift_compatibility_from_actions : AffineCompatStep := by
  intro cmFieldProps d V _ _ ε π φ ε' hφ hPointMul hRecAux
  have hW := cmFieldProps.hNormal2
  have hC := cmFieldProps.hNormalConsequence
  have hProp := cmFieldProps.hOrderBase2
  have hSC := cmFieldProps.hBranchStep
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', IsPermutationLift π ψ ∧ IsLabelingIsomorphism ψ ε ε'' := by
    refine cmFieldProps.hOrderStep (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [subsetWord, wordProduct2]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hPerm6⟩
      obtain ⟨σ, hσ⟩ := (hProp (d + 2) a b).1 hab
      have hAbNe : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (edgeSwap (ε'' a))),
        ((hProp (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' hPerm6).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne hAbNe.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hPerm6⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have hSquareEq : ∀ v g, walkEndpoint ε' v g = walkEndpoint ε'' v g := by
    refine act_eq_of_aut_gen_eq hW φ fun v i => ?_
    rw [hPointMul v i, (hPerm6.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have hReflectEq : ∀ i, edgeSwap (ε' i) = edgeSwap (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, hSquareEq]
  suffices hPermEq : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using hPermEq (π⁻¹ k)
    rw [this]
    exact hPerm6
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact eq_of_reflect_eq_of_not_diag hC hnd (hReflectEq _)
  have hDiag : (ε' (π i)).IsDiag := by
    by_contra h
    rw [eq_of_reflect_eq_of_not_diag hC h (hReflectEq _).symm] at hnd
    exact h hnd
  obtain ⟨c, hConjC⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply diag_of_reflect_eq_one
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (hPerm6.2 v (gen i)).1, hConjC]
    refine act_conj_gen_of_reflect_fixed hW ε'' v c (π i) ?_
    rw [reflect_eq_one_of_diag hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := hRecAux i hdi w hwi
  have hgen : gen i ≠ (1 : Order.InvolutionGroup (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : exists_conjugating ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((hPerm6.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : walkEndpoint ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (hConjC ▸ retract_conj_gen_of_not_mem hW ε'' w c (π i) hx)
  have hx' : walkEndpoint ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← hSquareEq]
    by_contra hx
    exact h' (hConjC ▸ retract_conj_gen_of_not_mem hW ε' w c (π i) hx)
  rw [eq_diag_of_mem_diag hnd hx'', eq_diag_of_mem_diag hDiag hx']

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
