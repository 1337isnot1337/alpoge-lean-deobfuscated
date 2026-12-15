/- Reading edition
Constructs the free-group automorphism attached to a permutation, proves its
ordered-product action and composition under preserved inversions, and identifies powers
of block-reversal twists with cluster-conjugation automorphisms.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.A.AdjacentSwapAutomorphisms
import P.GeometricBounds.A.AdjacentInversionInduction

namespace ArithmeticCore.MilnorWood2.RootMonodromy.PermutationBraidAutomorphism

open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy Equiv

variable {d : ℕ}

theorem good_approx_unique {π : Perm (Fin d)} {φ φ' : MulAut (InvolutionGroup d)} (h : IsPermutationLift π φ) (h' : IsPermutationLift π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem good_approx_one : IsPermutationLift (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [subsetWord, wordProduct2]

private theorem lt_of_adjacent_swap_lt_of_not_reversed {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (hNonzero : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem exists_perm_aut_with_orderedProd (π : Perm (Fin d)) : ∃ φ : MulAut (InvolutionGroup d), IsPermutationLift π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (subsetWord P) = subsetWord (P.map π.toEmbedding) := by
  refine adjacent_inversion_induction d (fun π => ∃ φ : MulAut (InvolutionGroup d), IsPermutationLift π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (subsetWord P) = subsetWord (P.map π.toEmbedding)) ⟨1, good_approx_one, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, hPsiProp⟩
    obtain ⟨φ, hφ⟩ := (bivariate_swap_properties d a b).1 hab
    refine ⟨φ * ψ, ((bivariate_swap_properties d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have hPiMono : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine lt_of_adjacent_swap_lt_of_not_reversed hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, hPsiProp P hPiMono, ((bivariate_swap_properties d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem exists_perm_aut (π : Perm (Fin d)) : ∃ φ : MulAut (InvolutionGroup d), IsPermutationLift π φ :=
  (exists_perm_aut_with_orderedProd π).imp fun _ h => h.1

theorem perm_aut_map_orderedProd {π : Perm (Fin d)} {φ : MulAut (InvolutionGroup d)} (h : IsPermutationLift π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (subsetWord P) = subsetWord (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := exists_perm_aut_with_orderedProd π
  rw [good_approx_unique h hψ]
  exact hc P hP

theorem perm_aut_mul_of_preservesInversions {π π' : Perm (Fin d)} {φ φ' : MulAut (InvolutionGroup d)} (h : IsPermutationLift π φ) (h' : IsPermutationLift π' φ')
    (hCompat81 : PreservesInversions π π') : IsPermutationLift (π' * π) (φ' * φ) := by
  choose lift hlift using exists_perm_aut (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, PreservesInversions π π' → ∀ ψ, IsPermutationLift π ψ → IsPermutationLift (π' * π) (lift π' * ψ) := by
    refine adjacent_inversion_induction d (fun π' => ∀ π, PreservesInversions π π' → ∀ ψ, IsPermutationLift π ψ → IsPermutationLift (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [good_approx_unique (hlift 1) good_approx_one]
      simpa using hψ
    · rintro π' a b hab hlt IH π hCompat81 ψ hψ
      obtain ⟨φ, hφ⟩ := (bivariate_swap_properties d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        good_approx_unique (hlift _) (((bivariate_swap_properties d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have hRelated : PreservesInversions π π' := fun p q hpq hinv => by
        refine lt_of_adjacent_swap_lt_of_not_reversed hab (by simpa [Perm.mul_apply] using hCompat81 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := hCompat81 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((bivariate_swap_properties d a b).2 φ hφ).2 _ _ hlt' (IH π hRelated ψ hψ)
  rw [good_approx_unique h' (hlift π')]
  exact key π' π hCompat81 φ h

private theorem filter_union_eq_append_of_lt {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := filter_union_eq_append_of_lt h t hl.2
    by_cases ha : a ∈ P
    · have haNotQ : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, haNotQ, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem ordered_prod_union_of_forall_lt {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    subsetWord (P ∪ Q) = subsetWord P * subsetWord Q := by
  simp only [subsetWord, wordProduct2]
  rw [filter_union_eq_append_of_lt h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem ordered_prod_singleton (i : Fin d) : subsetWord {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [subsetWord, wordProduct2, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem cluster_twist_pow_of_block_reversal {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (InvolutionGroup d)} (hφ : IsPermutationLift ρ φ) (hφ' : IsPermutationLift ρ⁻¹ φ') (n : ℕ) :
    isColorTwist col n ((φ' * φ) ^ n) := by
  have hColOrder : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k hNonzero hlt
    rcases lt_or_gt_of_ne hNonzero with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have hColLt2 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q hNonzero hqp =>
    lt_of_le_of_ne (hcol hqp.le) hNonzero
  have hB : ∀ i j, j ∈ colorClass col i ↔ col j = col i := fun i j => by simp [colorClass]
  have hMapInv3 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ colorClass col i → (∀ a ∈ J, ∀ b ∈ colorClass col i, b < a → b ∈ J) →
      (φ' * φ) (subsetWord J) = (subsetWord (colorClass col i))⁻¹ * subsetWord J * subsetWord (colorClass col i) ∧
        (φ' * φ) (subsetWord (colorClass col i)) = subsetWord (colorClass col i) := by
    intro i J hJB hJ3
    set B := colorClass col i with hBDef
    set J' := B \ J with hJ'
    have hBMem : ∀ j, j ∈ B ↔ col j = col i := hB i
    have hJLt : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (hJ3 a ha b hb.1 h) hb.2
    have hBUnion : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : subsetWord B = subsetWord J * subsetWord J' := by rw [hBUnion]; exact ordered_prod_union_of_forall_lt hJLt
    have e1 : φ (subsetWord J) = subsetWord (J.map ρ.toEmbedding) := perm_aut_map_orderedProd hφ J fun p hp q hq hqp => by
      have hColEq3 := (hBMem p).1 (hJB hp)
      have hColNe2 : ¬col q = col i := fun h => hq (hJ3 p hp q ((hBMem q).2 h) hqp)
      exact h1 q p (hColLt2 p q (fun h => hColNe2 (h.trans hColEq3)) hqp)
    have hPhiB : φ (subsetWord B) = subsetWord (B.map ρ.toEmbedding) := perm_aut_map_orderedProd hφ B fun p hp q hq hqp => by
      have hColEq3 := (hBMem p).1 hp
      have hColNe2 : ¬col q = col i := fun h => hq ((hBMem q).2 h)
      exact h1 q p (hColLt2 p q (fun h => hColNe2 (h.trans hColEq3)) hqp)
    have e2 : subsetWord (B.map ρ.toEmbedding) = subsetWord (J'.map ρ.toEmbedding) * subsetWord (J.map ρ.toEmbedding) := by
      rw [hBUnion, Finset.map_union, Finset.union_comm]
      refine ordered_prod_union_of_forall_lt ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := hJLt b hb a ha
      have hca : col a = col i := (hBMem a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (hBMem b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have hPhiJ : φ' (subsetWord (J'.map ρ.toEmbedding)) = subsetWord J' := by
      rw [perm_aut_map_orderedProd hφ' _ ?_, hMapInv3]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases hKNotMem : k ∈ B
      · have hkJ : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨hKNotMem, h⟩)
        exact hJLt k hkJ a ha
      · have hca : col a = col i := (hBMem a).1 (Finset.mem_sdiff.1 ha).1
        exact hColOrder a k (fun h => hKNotMem ((hBMem k).2 (h.trans hca))) hqp
    have hPhiMap3 : φ' (subsetWord (B.map ρ.toEmbedding)) = subsetWord B := by
      rw [perm_aut_map_orderedProd hφ' _ ?_, hMapInv3]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hKNotMem : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (hBMem a).1 ha
      exact hColOrder a k (fun h => hKNotMem ((hBMem k).2 (h.trans hca))) hqp
    have hCardJ : subsetWord (J.map ρ.toEmbedding) = (subsetWord (J'.map ρ.toEmbedding))⁻¹ * subsetWord (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, hCardJ, map_mul, map_inv, hPhiJ, hPhiMap3, hsplit]
      group
    · rw [MulAut.mul_apply, hPhiB, hPhiMap3]
  have hgen : ∀ i, (φ' * φ) (gen i) = (subsetWord (colorClass col i))⁻¹ * gen i * subsetWord (colorClass col i) ∧
      (φ' * φ) (subsetWord (colorClass col i)) = subsetWord (colorClass col i) := by
    intro i
    set blockLt := (colorClass col i).filter (· < i)
    set blockLe := (colorClass col i).filter (· ≤ i)
    have hi : i ∈ colorClass col i := (hB i i).2 rfl
    have hJ2 : blockLe = blockLt ∪ {i} := by
      ext j
      simp only [blockLt, blockLe, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have hBlockLe : subsetWord blockLe = subsetWord blockLt * gen i := by
      rw [hJ2, ordered_prod_union_of_forall_lt, ordered_prod_singleton]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have hKeyLt := key i blockLt (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have hKeyLe := key i blockLe (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (subsetWord blockLt)⁻¹ * subsetWord blockLe := by rw [hBlockLe]; group
    refine ⟨?_, hKeyLt.2⟩
    rw [hg, map_mul, map_inv, hKeyLt.1, hKeyLe.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end ArithmeticCore.MilnorWood2.RootMonodromy.PermutationBraidAutomorphism
