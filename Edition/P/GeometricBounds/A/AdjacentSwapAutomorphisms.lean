/- Reading edition
Constructs braid-like automorphisms of the involution-generated group for adjacent
indices, showing they permute subset words by the swap and propagate the
inversion-conjugation approximation property along adjacent transpositions.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

open Equiv

variable {d : ℕ}

private lemma gen_mul_self (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma gen_mul_gen_mul_cancel2 (i : Fin d) (g : InvolutionGroup d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private lemma gen_inv (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private lemma eval_word_nil : wordProduct2 ([] : List (Fin d)) = 1 := rfl

private lemma word_product_cons3 (x : Fin d) (l : List (Fin d)) : wordProduct2 (x :: l) = gen x * wordProduct2 l := by
  simp [wordProduct2]

private lemma word_product_append2 (l l' : List (Fin d)) : wordProduct2 (l ++ l') = wordProduct2 l * wordProduct2 l' := by
  simp [wordProduct2]

private def liftInvolutions (f : Fin d → InvolutionGroup d) (hf : ∀ i, f i * f i = 1) : InvolutionGroup d →* InvolutionGroup d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma lift_involutions_gen (f : Fin d → InvolutionGroup d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    liftInvolutions f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma hom_ext_on_gen {φ ψ : InvolutionGroup d →* InvolutionGroup d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma fixes_word_of_fixes_gens (φ : MulAut (InvolutionGroup d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (wordProduct2 l) = wordProduct2 l := by
  induction l with
  | nil => simp [eval_word_nil]
  | cons x l ih =>
    rw [word_product_cons3, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma fin_range_split_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def braidForward (a b i : Fin d) : InvolutionGroup d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def braidBackward (a b i : Fin d) : InvolutionGroup d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma conj_square_eq_one (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, gen_mul_gen_mul_cancel2, gen_mul_self]

private lemma braid_forward_sq (a b i : Fin d) :
    braidForward a b i * braidForward a b i = 1 := by
  unfold braidForward; split_ifs <;> simp only [gen_mul_self, conj_square_eq_one]

private lemma braid_backward_sq (a b i : Fin d) :
    braidBackward a b i * braidBackward a b i = 1 := by
  unfold braidBackward; split_ifs <;> simp only [gen_mul_self, conj_square_eq_one]

private lemma ne_of_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma lt_of_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma exists_braid_automorphism {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, IsAdjacentSwapLift a b φ := by
  have hAB := ne_of_adjacent hab
  let f := liftInvolutions (braidForward a b) (braid_forward_sq a b)
  let g := liftInvolutions (braidBackward a b) (braid_backward_sq a b)
  have hf : ∀ i, f (gen i) = braidForward a b i := lift_involutions_gen _ _
  have hg : ∀ i, g (gen i) = braidBackward a b i := lift_involutions_gen _ _
  have hgf : g.comp f = MonoidHom.id _ := hom_ext_on_gen fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, braidForward]
    split_ifs with h₁ h₂
    · simp [hg, braidBackward, hAB.symm, h₁]
    · simp [hg, braidBackward, hAB.symm, h₂, mul_assoc, gen_mul_gen_mul_cancel2, gen_mul_self]
    · simp [hg, braidBackward, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := hom_ext_on_gen fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, braidBackward]
    split_ifs with h₁ h₂
    · simp [hf, braidForward, hAB.symm, h₁, mul_assoc, gen_mul_gen_mul_cancel2, gen_mul_self]
    · simp [hf, braidForward, h₂]
    · simp [hf, braidForward, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, braidForward]
  · show f (gen b) = _
    simp [hf, braidForward, hAB.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, braidForward, h₁, h₂]

private lemma subset_word_split {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    subsetWord P = wordProduct2 (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * wordProduct2 (l₂.filter (· ∈ P)))) := by
  rw [subsetWord, e, List.filter_append, word_product_append2, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, word_product_cons3]

private lemma mem_map_swap_iff {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma braid_maps_subset_word {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (InvolutionGroup d)}
    (hφ : IsAdjacentSwapLift a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (subsetWord P) = subsetWord (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := lt_of_adjacent hab
  have hL1Ne : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have hL2Ne : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (wordProduct2 (l.filter (· ∈ Q))) = wordProduct2 (l.filter (· ∈ Q)) := fun l hl Q =>
    fixes_word_of_fixes_gens φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have hListNe : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [subset_word_split e, subset_word_split e, map_mul, map_mul, map_mul, fix l₁ hL1Ne,
    fix l₂ hL2Ne, hListNe l₁ hL1Ne, hListNe l₂ hL2Ne]
  simp only [mem_map_swap_iff, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, gen_mul_gen_mul_cancel2]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma swap_mul_inv_apply (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma swap_lt_iff_lt_swap {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma inversion_set_swap_eq {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_iff, Perm.mul_apply,
    swap_mul_inv_apply]
  refine and_congr_left fun hq => swap_lt_iff_lt_swap hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma inversion_word_swap_at_b {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    subsetWord ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * subsetWord (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := lt_of_adjacent hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [subset_word_split e, subset_word_split e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_iff, Perm.mul_apply,
    swap_mul_inv_apply, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, eval_word_nil, one_mul, one_mul]

private lemma good_approx_swap {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (InvolutionGroup d)}
    (hφ : IsAdjacentSwapLift a b φ) {π : Perm (Fin d)} {ψ : MulAut (InvolutionGroup d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : IsPermutationLift π ψ) : IsPermutationLift (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, braid_maps_subset_word hab hφ _ hS]
  by_cases hp : π p = b
  · rw [inversion_word_swap_at_b hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      gen_inv]
    simp only [mul_assoc]
  · rw [inversion_set_swap_eq hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem bivariate_swap_properties : AdjacentSwapLiftProperties := fun _ _ _ =>
  ⟨exists_braid_automorphism, fun _ hφ => ⟨braid_maps_subset_word hφ.1 hφ, fun _ _ hπ hψ => good_approx_swap hφ.1 hφ hπ hψ⟩⟩

end ArithmeticCore.MilnorWood2.Order
