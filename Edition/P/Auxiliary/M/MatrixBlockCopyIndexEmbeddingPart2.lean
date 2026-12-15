/- Reading edition
Embeds component tensors into a block tensor through copy indices, computes block entries
and weights, and proves the block construction is monotone under the local kernel and
reachability relations.
-/

module

public import P.Auxiliary.L.LocalKernelCompatibilityRelationPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Compatibility
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def copyIndex (a : ι → Compatibility A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (matrixBlock a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → Compatibility A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem copy_index_same (l) : copyIndex a i y (some ⟨i, l⟩) = some (y l) := by
  simp [copyIndex]; rfl

open Classical in
theorem copy_index_ne (h : j ≠ i) (l) : copyIndex a i y (some ⟨j, l⟩) = none := by
  simp [copyIndex, Function.update_of_ne h]; rfl

theorem eq_copy_index_iff {z : ∀ o, (matrixBlock a).X o} : z = copyIndex a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => copy_index_ne y h l, copy_index_same y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, copy_index_same]
  · rw [h1 j l h, copy_index_ne y h]

theorem copy_index_injective : Function.Injective (copyIndex a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((copy_index_same y l).symm.trans ((congrFun h _).trans (copy_index_same y' l)))

theorem upper_stack_copy_index : (matrixBlock a).UpperStack (copyIndex a i y) = (a i).UpperStack y := by
  show ∑ o : Option (Σ j, (a j).L), (matrixBlock a).wt o (copyIndex a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((matrixBlock a).wt _) (copy_index_ne y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((matrixBlock a).wt _) (copy_index_same y l)).trans rfl) rfl
end emb

theorem matrix_block_tensor_expansion (a : ι → Compatibility A) (ω : ι × A) (z) :
    (matrixBlock a).T ω z = ∑ y, ratIndicator (z = copyIndex a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [eq_copy_index_iff, rat_indicator_and, mul_assoc]
  simp only [matrixBlock, WeightedTensor.embedBranch, ite_eq_rat_indicator_mul, mul_sum]

theorem matrix_block_tensor_copy_index (a : ι → Compatibility A) (i : ι) (ω : A) (y) :
    (matrixBlock a).T (i, ω) (copyIndex a i y) = (a i).T ω y := by
  rw [matrix_block_tensor_expansion]; simp only [copy_index_injective.eq_iff, sum_indicator_eq_mul_rev]

theorem exists_copy_index_of_tensor_ne_zero {a : ι → Compatibility A} {ω : ι × A} {z} (h : (matrixBlock a).T ω z ≠ 0) :
    ∃ y, z = copyIndex a ω.1 y := by
  rw [matrix_block_tensor_expansion] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem matrix_block_tensor_zero_of_tag_ne {a : ι → Compatibility A} {ω : ι × A} {z : ∀ o, (matrixBlock a).X o} (h : z none ≠ ω.1) :
    (matrixBlock a).T ω z = 0 := by
  exact if_neg h

theorem matrix_block_sum_eq_selected_sum [Fintype A] (a : ι → Compatibility A) (f : ι × A → ℚ) (z : ∀ o, (matrixBlock a).X o) :
    ∑ α, f α * (matrixBlock a).T α z = ∑ ω, f (z none, ω) * (matrixBlock a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [matrix_block_tensor_zero_of_tag_ne (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem copy_index_indicator_mem (a : ι → Compatibility A) (i : ι) :
    (fun z y => ratIndicator (z = copyIndex a i y)) ∈ localKernelMonoid (matrixBlock a).X (a i).X (matrixBlock a).d (a i).d := by
  refine indicator_mem_of_local_forall (matrixBlock a).d (fun o z y => z o = copyIndex a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : copyIndex a i y₁ o = copyIndex a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [copy_index_same, copy_index_same, h' l rfl]
    · rw [copy_index_ne _ hj, copy_index_ne _ hj]
  dsimp only
  rw [h o rfl, this]

theorem matrix_block_comap_loc_component (a : ι → Compatibility A) (i : ι) : ((matrixBlock a).comap2 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, copy_index_indicator_mem a i, fun ω z => matrix_block_tensor_expansion a (i, ω) z, fun ω z y _ h => by
    obtain rfl := rat_indicator_ne_zero_iff.1 h; exact (upper_stack_copy_index y).le⟩

theorem component_loc_matrix_block_comap (a : ι → Compatibility A) (i : ι) : (a i).Loc ((matrixBlock a).comap2 (Prod.mk i)) := by
  refine Loc.of_finite_expansion (P := fun _ => ∀ l, (a i).X l) (fun _ => copyIndex a i) (fun ω => (a i).T ω)
    (fun ω => matrix_block_tensor_expansion a (i, ω)) (local_kernel_swap (copy_index_indicator_mem a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [copy_index_injective.eq_iff, sum_indicator_eq_mul2]
  · obtain rfl := copy_index_injective (rat_indicator_ne_zero_iff.1 h); exact (upper_stack_copy_index _).ge

theorem Loc.of_matrix_block_relations {a : ι → Compatibility A} {e : Compatibility (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, ratIndicator (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.UpperStack (n i y) ≤ (a i).UpperStack y)
    {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ l, e.X l) → (∀ o, (matrixBlock a).X o) → Prop)
    (hR : ∀ j, DependsOnLabel e.d (matrixBlock a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (copyIndex a i y)) ↔ x = n i y) :
    e.Loc (matrixBlock a) := by
  refine Loc.of_finite_expansion (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => copyIndex a ω.1) (fun ω => (a ω.1).T ω.2)
    (matrix_block_tensor_expansion a) (indicator_mem_of_local_forall z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (rat_indicator_ne_zero_iff.1 hK); exact (hw _ y).trans (upper_stack_copy_index y).ge

theorem matrix_block_comap_loc_reindexed (a : ι → Compatibility A) (g : P → ι) :
    ((matrixBlock a).comap2 (Prod.map g id)).Loc (matrixBlock fun p => a (g p)) := by
  refine Loc.of_matrix_block_relations (fun p => copyIndex a (g p)) (fun ω => matrix_block_tensor_expansion a _) (fun p y => (upper_stack_copy_index y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (eq_copy_index_iff (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (copy_index_ne (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [copy_index_same] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [copy_index_same]; exact h2 l)
    · exact Or.inl (copy_index_ne (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [copy_index_same]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def choosePairValue {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def blockActiveAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def blockMatchesAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def blockEmptyAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def liftBlockKernel (a a' : ι → Compatibility A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlane)
    (x : ∀ o, (matrixBlock a).X o) (x' : ∀ o, (matrixBlock a').X o) : ℚ :=
  ratIndicator (blockActiveAt a' i z x') * choosePairValue B (fun p => blockMatchesAt a i z x p.1 ∧ blockMatchesAt a' i z x' p.2) +
    ratIndicator (¬blockActiveAt a' i z x') * ratIndicator (blockEmptyAt a i z x)

section factor
variable {a a' : ι → Compatibility A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlane}

private theorem block_predicates_congr {x₁ x₂ : ∀ o, (matrixBlock a).X o} (h : ∀ o, (matrixBlock a).d o = z → x₁ o = x₂ o) :
    blockActiveAt a i z x₁ = blockActiveAt a i z x₂ ∧ blockMatchesAt a i z x₁ = blockMatchesAt a i z x₂ ∧
      blockEmptyAt a i z x₁ = blockEmptyAt a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [blockActiveAt, blockMatchesAt, blockEmptyAt, e, e0]

private theorem lift_block_kernel_local : DependsOnLabel (matrixBlock a).d (matrixBlock a').d z (liftBlockKernel a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := block_predicates_congr (i := i) h
  obtain ⟨s, e₁', -⟩ := block_predicates_congr (i := i) h'
  unfold liftBlockKernel
  rw [e₁, e₂, s, e₁']

private theorem lift_block_kernel_other_copy {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    liftBlockKernel a a' i B z x (copyIndex a' j y') = ratIndicator (blockEmptyAt a i z x) := by
  have hs : ¬blockActiveAt a' i z (copyIndex a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (copy_index_ne y' hj l)
  rw [liftBlockKernel, rat_indicator_of_false hs, rat_indicator_of_true hs, zero_mul, zero_add, one_mul]

private theorem lift_block_kernel_same_copy (x) (y' : ∀ l, (a' i).X l) :
    liftBlockKernel a a' i B z x (copyIndex a' i y') =
    choosePairValue B fun p => blockMatchesAt a i z x p.1 ∧ blockMatchesAt a' i z (copyIndex a' i y') p.2 := by
  have hs : blockActiveAt a' i z (copyIndex a' i y') :=
    ⟨fun _ => rfl, fun l _ => (copy_index_same y' l).trans_ne (Option.some_ne_none _)⟩
  rw [liftBlockKernel, rat_indicator_of_true hs, rat_indicator_of_false (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem lift_block_kernel_copy_copy (hB : DependsOnLabel (a i).d (a' i).d z B) (y) (y') :
    liftBlockKernel a a' i B z (copyIndex a i y) (copyIndex a' i y') = B y y' := by
  have h : ∃ p : _ × _, blockMatchesAt a i z (copyIndex a i y) p.1 ∧ blockMatchesAt a' i z (copyIndex a' i y') p.2 :=
    ⟨(y, y'), fun l _ => copy_index_same y l, fun l _ => copy_index_same y' l⟩
  rw [lift_block_kernel_same_copy, choosePairValue, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (copy_index_same y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (copy_index_same y' l))

private theorem exists_some_of_lift_kernel_ne_zero {x} {y'} (h : liftBlockKernel a a' i B z x (copyIndex a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [lift_block_kernel_same_copy, choosePairValue] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem matrix_block_directions_included {a a' : ι → Compatibility A} (h : ∀ i, (a i).CompatibilityConditions (a' i)) : (matrixBlock a).CompatibilityConditions (matrixBlock a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem matrix_block_loc {a a' : ι → Compatibility A} (ho : ∀ i, (a i).CompatibilityConditions (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (matrixBlock a).Loc (matrixBlock a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have hDigitMemZ : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB hPreliminary using fun i => exists_label_factorization (hK i) (Z i) (mem_insert_self 0 _) (hDigitMemZ i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (matrixBlock a).X o) (x' : ∀ o, (matrixBlock a').X o) :=
    ratIndicator (x none = x' none) * ∏ i, ∏ z ∈ Z i, liftBlockKernel a a' i (B i z) z x x'
  have hE : ∀ i y y', L (copyIndex a i y) (copyIndex a' i y') = K i y y' := fun i y y' => by
    have h0 : copyIndex a i y none = copyIndex a' i y' none := rfl
    dsimp only [L]
    rw [hPreliminary, rat_indicator_of_true h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => lift_block_kernel_copy_copy (hB i z) y y'
    · rw [lift_block_kernel_other_copy hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        rat_indicator_of_true (show blockEmptyAt a j z (copyIndex a i y) from fun l _ => copy_index_ne y hj l)]
  have hL : ∀ i x y', L x (copyIndex a' i y') ≠ 0 → ∃ y, x = copyIndex a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, rat_indicator_ne_zero_iff] at hx
    choose y hy using fun l => exists_some_of_lift_kernel_ne_zero (hx.2 i (mem_univ i) _ (hDigitMemZ i l)) rfl
    refine ⟨y, (eq_copy_index_iff y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (hDigitMemZ j l)
    rw [lift_block_kernel_other_copy hj (ho j l)] at this
    exact rat_indicator_ne_zero_iff.1 this l rfl
  refine Loc.of_finite_expansion (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => copyIndex a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (matrix_block_tensor_expansion a') (K := L)
    (mul_mem_local_kernel_monoid (DependsOnLabel.mem_hom_iff_intertwines (z := 0) ?_) (prod_mem_local_kernel_monoid _ fun i _ => prod_mem_local_kernel_monoid _ fun z _ =>
      (lift_block_kernel_local (B := B i z)).mem_hom_iff_intertwines)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = copyIndex a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [matrix_block_tensor_copy_index, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (matrixBlock a).T (i, ω) x = 0 from by_contra fun h0 => hx (exists_copy_index_of_tensor_ne_zero h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (upper_stack_copy_index y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (upper_stack_copy_index y').ge)

theorem matrix_block_mono2 {a a' : ι → Compatibility A} (h : ∀ i, (a i).Reaches (a' i)) : (matrixBlock a).Reaches (matrixBlock a') := by
  exact (refl_trans_gen_pi_of_finite (fun _ => ForwardStep.refl2) h).lift matrixBlock fun _ _ hs => forward_step_iff_directions_and_loc.2
    ⟨matrix_block_directions_included fun i => (forward_step_iff_directions_and_loc.1 (hs i)).1,
      matrix_block_loc (fun i => (forward_step_iff_directions_and_loc.1 (hs i)).1) fun i => (forward_step_iff_directions_and_loc.1 (hs i)).2⟩

end AuxiliaryTheory.PlanarValuation.Compatibility
