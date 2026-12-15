/- Reading edition
Constructs truncated permutation actions on bounded reduced words, proves finiteness of
factored permutation cocycles, and builds finite-index action kernels to establish
residual finiteness for compatible automorphism subgroups.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

noncomputable section

open Filter Equiv

namespace ArithmeticCore.MilnorWood2.Monodromy
open _root_.ArithmeticCore.MilnorWood2.Order

section BasisConstruction

variable {d : ℕ}

private abbrev BoundedReducedWord (d j : ℕ) : Type := {l : List (Fin d) // IsReducedWord l ∧ l.length ≤ j}

private lemma finite_boundedReducedWord (d j : ℕ) : Finite (BoundedReducedWord d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | IsReducedWord l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def truncCons (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma truncCons_mem {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : IsReducedWord l ∧ l.length ≤ j) :
    IsReducedWord (truncCons j i l) ∧ (truncCons j i l).length ≤ j := by
  unfold truncCons
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy hyEq
    subst hyEq
    exact h1 hy
  · exact h

private lemma truncCons_involutive {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : IsReducedWord l ∧ l.length ≤ j) :
    truncCons j i (truncCons j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [truncCons, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [truncCons, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [truncCons, ha, hj]

private def truncConsPerm (j : ℕ) (i : Fin d) : Perm (BoundedReducedWord d j) :=
  Function.Involutive.toPerm (fun l => ⟨truncCons j i l.1, truncCons_mem i l.2⟩)
    fun l => Subtype.ext (truncCons_involutive i l.2)

private def truncActionHom (d j : ℕ) : Order.InvolutionGroup d →* Perm (BoundedReducedWord d j) :=
  PresentedGroup.toGroup (f := truncConsPerm j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [truncConsPerm]
    exact Subtype.ext (truncCons_involutive i l.2))

private lemma truncActionHom_gen (j : ℕ) (i : Fin d) : truncActionHom d j (gen i) = truncConsPerm j i :=
  PresentedGroup.toGroup.of _

private lemma wordProd_cons (a : Fin d) (w : List (Fin d)) : wordProduct2 (a :: w) = gen a * wordProduct2 w := by
  simp [wordProduct2]

private def nilBoundedWord (d j : ℕ) : BoundedReducedWord d j := ⟨[], by simp [IsReducedWord], by simp⟩

private lemma truncActionHom_evalWord_nil {j : ℕ} :
    ∀ w : List (Fin d), IsReducedWord w → w.length ≤ j → (truncActionHom d j (wordProduct2 w) (nilBoundedWord d j)).1 = w
  | [], _, _ => by simp [wordProduct2, nilBoundedWord]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := truncActionHom_evalWord_nil w hw.tail hlen.le
    rw [wordProd_cons, map_mul, Perm.mul_apply, truncActionHom_gen]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [truncConsPerm, Function.Involutive.coe_toPerm, truncCons, ih]
    simp [hhead, hlen]

private lemma eq_one_of_truncActionHom_eq_one (hDyadic3 : UniqueNormalization) {x : Order.InvolutionGroup d}
    (hx : ∀ j, truncActionHom d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := hDyadic3 d x
  have h := truncActionHom_evalWord_nil w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end BasisConstruction

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def factoredCocycles (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.InvolutionGroup d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (walkEndpoint ε v g) h) ∧ ∀ v g h, exists_conjugating ε v g = exists_conjugating ε v h → c v g = c v h}

private lemma comp_aut_mem_factoredCocycles [Fintype V] (carry : ConjugacyGroupoidLaws) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.InvolutionGroup (d + 2))} (hψ : IsLabelingIsomorphism ψ ε ε) {c : V → Order.InvolutionGroup (d + 2) → Perm L} (hc : c ∈ factoredCocycles ε L) :
    (fun v g => c v (ψ g)) ∈ factoredCocycles ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma factoredCocycle_one [Fintype V] (hNormal2 : wordActionLaws) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.InvolutionGroup (d + 2) → Perm L} (hc : c ∈ factoredCocycles ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (hNormal2 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma factoredCocycle_eq_of_gen [Fintype V] (hNormal2 : wordActionLaws) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.InvolutionGroup (d + 2) → Perm L} (hc : c ∈ factoredCocycles ε L) (hc' : c' ∈ factoredCocycles ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (wordProduct2 l) = c' v (wordProduct2 l)
  | [], v => by
    rw [show wordProduct2 ([] : List (Fin (d + 2))) = 1 by simp [wordProduct2], factoredCocycle_one hNormal2 hc, factoredCocycle_one hNormal2 hc']
  | i :: l, v => by rw [wordProd_cons, hc.1, hc'.1, h, factoredCocycle_eq_of_gen hNormal2 hc hc' h l]

private lemma finite_factoredCocycles [Fintype V] (hDyadic3 : UniqueNormalization) (hNormal2 : wordActionLaws) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (factoredCocycles ε L) := by
  refine Finite.of_injective (fun c : factoredCocycles ε L => fun v i => c.1 v (gen i)) fun c c' hcEq => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := hDyadic3 (d + 2) g
  exact factoredCocycle_eq_of_gen hNormal2 c.2 c'.2 (fun v i => congrFun (congrFun hcEq v) i) l v

private def autActOnCocycles [Fintype V] (carry : ConjugacyGroupoidLaws) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.InvolutionGroup (d + 2)))) (hH : ∀ φ ∈ H, IsLabelingIsomorphism φ ε ε) (L : Type) :
    H →* Perm (factoredCocycles ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), comp_aut_mem_factoredCocycles carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), comp_aut_mem_factoredCocycles carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem residually_finite_compat_subgroup : wordLawsImpliesResidualSeparation := by
  intro hDyadic3 hNormal2 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (autActOnCocycles carry ε H hH (BoundedReducedWord (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := finite_boundedReducedWord (d + 2) j
    have := finite_factoredCocycles hDyadic3 hNormal2 ε (BoundedReducedWord (d + 2) j)
    exact ⟨(autActOnCocycles carry ε H hH (BoundedReducedWord (d + 2) j)).normal_ker,
      inferInstanceAs (autActOnCocycles carry ε H hH (BoundedReducedWord (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have hMemFamily : ∀ j, (fun v g => truncActionHom (d + 2) j (exists_conjugating ε v g)) ∈ factoredCocycles ε (BoundedReducedWord (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((hNormal2 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, truncActionHom (d + 2) j (exists_conjugating ε v g) = truncActionHom (d + 2) j (exists_conjugating ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : factoredCocycles ε (BoundedReducedWord (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, hMemFamily j⟩)
      simpa [autActOnCocycles, MulAut.inv_apply_self] using this
    have h1 := eq_one_of_truncActionHom_eq_one hDyadic3 (x := (exists_conjugating ε v (φ.1 g))⁻¹ * exists_conjugating ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end ArithmeticCore.MilnorWood2.Monodromy
