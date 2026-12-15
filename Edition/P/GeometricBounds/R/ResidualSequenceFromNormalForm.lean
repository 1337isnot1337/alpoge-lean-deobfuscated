/- Reading edition
Uses actions on reduced words of bounded length to build finite-index kernels of
automorphism actions on finite permutation representations, giving a residual subgroup
sequence from unique normal forms.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Filter Equiv

namespace ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private abbrev BoundedReducedWord (d j : ℕ) : Type := {l : List (Fin d) // IsReducedWord l ∧ l.length ≤ j}

private lemma finite_bounded_reduced_words (d j : ℕ) : Finite (BoundedReducedWord d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | IsReducedWord l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def boundedPrepend (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma bounded_prepend_preserves_reduced_length {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : IsReducedWord l ∧ l.length ≤ j) :
    IsReducedWord (boundedPrepend j i l) ∧ (boundedPrepend j i l).length ≤ j := by
  unfold boundedPrepend
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy hyEq
    subst hyEq
    exact h1 hy
  · exact h

private lemma bounded_prepend_involutive {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : IsReducedWord l ∧ l.length ≤ j) :
    boundedPrepend j i (boundedPrepend j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [boundedPrepend, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [boundedPrepend, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [boundedPrepend, ha, hj]

private def boundedPrependPerm (j : ℕ) (i : Fin d) : Perm (BoundedReducedWord d j) :=
  Function.Involutive.toPerm (fun l => ⟨boundedPrepend j i l.1, bounded_prepend_preserves_reduced_length i l.2⟩)
    fun l => Subtype.ext (bounded_prepend_involutive i l.2)

private def boundedWordAction (d j : ℕ) : InvolutionGroup d →* Perm (BoundedReducedWord d j) :=
  PresentedGroup.toGroup (f := boundedPrependPerm j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [boundedPrependPerm]
    exact Subtype.ext (bounded_prepend_involutive i l.2))

private lemma bounded_word_action_gen (j : ℕ) (i : Fin d) : boundedWordAction d j (gen i) = boundedPrependPerm j i :=
  PresentedGroup.toGroup.of _

private lemma word_product_cons (a : Fin d) (w : List (Fin d)) : wordProduct2 (a :: w) = gen a * wordProduct2 w := by
  simp [wordProduct2]

private def emptyBoundedWord (d j : ℕ) : BoundedReducedWord d j := ⟨[], by simp [IsReducedWord], by simp⟩

private lemma bounded_word_action_empty {j : ℕ} :
    ∀ w : List (Fin d), IsReducedWord w → w.length ≤ j → (boundedWordAction d j (wordProduct2 w) (emptyBoundedWord d j)).1 = w
  | [], _, _ => by simp [wordProduct2, emptyBoundedWord]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := bounded_word_action_empty w hw.tail hlen.le
    rw [word_product_cons, map_mul, Perm.mul_apply, bounded_word_action_gen]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [boundedPrependPerm, Function.Involutive.coe_toPerm, boundedPrepend, ih]
    simp [hhead, hlen]

private lemma finite_perm_hom (L : Type) [Finite L] : Finite (InvolutionGroup d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def precompAutAction (L : Type) : MulAut (InvolutionGroup d) →* Perm (InvolutionGroup d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem residual_sequence_from_normal_form : ResidualSequenceFromNormalForm := by
  intro hInput d
  refine ⟨fun j => (precompAutAction (d := d) (BoundedReducedWord d j)).ker, fun j => ?_, ?_⟩
  · have := finite_bounded_reduced_words d j
    have := finite_perm_hom (d := d) (BoundedReducedWord d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, hwBound⟩, -⟩ := hInput d (g⁻¹ * φ g)
  have hwNe : w ≠ [] := by
    rintro rfl
    rw [wordProduct2, List.map_nil, List.prod_nil] at hwBound
    exact hg (inv_mul_eq_one.1 hwBound.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => hwNe ?_⟩
  have hfix : (boundedWordAction d j).comp φ.symm.toMonoidHom = boundedWordAction d j :=
    congrArg (· (boundedWordAction d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : boundedWordAction d j (φ g) = boundedWordAction d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := bounded_word_action_empty w hw hj
  rw [hwBound, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end ArithmeticCore.MilnorWood2.Order
