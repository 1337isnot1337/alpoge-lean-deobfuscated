/- Reading edition
Combines local cycle counts, isolated rectangle comparisons and ordered products of
reflections to construct edge labels describing frame monodromy.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open _root_.ArithmeticCore.MilnorWood2.Order _root_.ArithmeticCore.MilnorWood2.Monodromy

private theorem eq_one_of_cycle_count_eq_card {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem eq_swap_of_cycle_count_add_one {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra hNonzero
    push Not at hNonzero
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, hNonzero]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases hWitness : v = p
      · subst hWitness
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨hWitness, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw hTauNe4 =>
    hinj (Finset.mem_erase.2 ⟨hTauNe4, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra hNonzero
    exact hp (τ.injective (hfix (τ p) hp hNonzero))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun hTauNe4 => hw₂ (τ.injective (hTauNe4.trans hq.symm))

private theorem ordered_prod_eq_eval_sorted_list {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : subsetWord P = wordProduct2 l := by
  unfold subsetWord
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem generated_app_append {n : ℕ} (l₁ l₂ : List (Fin n)) : wordProduct2 (l₁ ++ l₂) = wordProduct2 l₁ * wordProduct2 l₂ := by
  simp [wordProduct2]

private theorem ordered_prod_union_of_lt {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    subsetWord (P ∪ Q) = subsetWord P * subsetWord Q := by
  rw [ordered_prod_eq_eval_sorted_list (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    generated_app_append]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem empty_eq_one {n : ℕ} : subsetWord (∅ : Finset (Fin n)) = 1 := by
  exact ordered_prod_eq_eval_sorted_list ∅ [] List.Pairwise.nil (by simp)

private theorem ordered_prod_singleton {n : ℕ} (i : Fin n) : subsetWord {i} = gen i := by
  rw [ordered_prod_eq_eval_sorted_list {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [wordProduct2]

private def IsIsolatingRectangle {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t

private theorem exists_isolating_radius (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra hNonzero
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, hNonzero⟩

private theorem local_branch_count_unique {k d : ℕ} {u : WeightedPlaneAndMonicCoefficients k d} {β : ℂ} {m n : ℕ} (hm : u.HasLocalBranchCount β m)
    (hn : u.HasLocalBranchCount β n) : m = n := by
  unfold WeightedPlaneAndMonicCoefficients.HasLocalBranchCount at hm hn
  obtain ⟨r, hr1, hrEq⟩ := (hm.and hn).exists
  exact hr1.symm.trans hrEq

private theorem frame_monodromy_eq_one_below {k d : ℕ} (hC : FrameMonodromyProps) (hk : 0 < k) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d)
    {a b h : ℝ} (hadm : IsSeparableRectangle u a b h) (hImLowerBound : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, IsSeparableAt u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (hImLowerBound ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have hAdmissible : IsSeparableRectangle u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk hAdmissible).2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b hAdmissible

private theorem exists_local_data2 {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', IsIsolatingRectangle u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := exists_isolating_radius (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := exists_isolating_radius (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with hNonzero | ⟨ht, htne⟩
  · exact hNonzero hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem regular_of_ne_exceptional_height {k d : ℕ} {u : WeightedPlaneAndMonicCoefficients k d} {β : ℂ} {a b h h' : ℝ} (hi : IsIsolatingRectangle u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (hNonzero : t ≠ β.im) : IsSeparableAt u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, hNonzero⟩
    · exact Or.inl hxr)

private theorem admissible_of_isolating_rectangle {k d : ℕ} {u : WeightedPlaneAndMonicCoefficients k d} {β : ℂ} {a b h h' : ℝ} (hi : IsIsolatingRectangle u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (hCNeRe : c ≠ β.re) (hCrNe : c' ≠ β.re)
    (ht : t ∈ Icc h h') (hNonzero : t ≠ β.im) : IsSeparableRectangle u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl hCNeRe), hi.2.2 c' hc' s (Or.inl hCrNe)⟩,
    fun x hx => regular_of_ne_exceptional_height (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht hNonzero⟩

private theorem frame_jump_eq_of_nested_rectangles {k d : ℕ} (hC : FrameMonodromyProps) (hk : 0 < k) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : IsIsolatingRectangle u β a b h h') (hi' : IsIsolatingRectangle u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (admissible_of_isolating_rectangle hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => regular_of_ne_exceptional_height hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (admissible_of_isolating_rectangle hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => regular_of_ne_exceptional_height hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht hNonzero
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (admissible_of_isolating_rectangle hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht hNonzero)).1 b'
      (admissible_of_isolating_rectangle hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht hNonzero)
    have e₂ := (hC k d S u a b' t hk (admissible_of_isolating_rectangle hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht hNonzero)).1 b
      (admissible_of_isolating_rectangle hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht hNonzero)
    have o₁ : S.M u a a' t = 1 :=
      frame_monodromy_eq_one_below hC hk S u (admissible_of_isolating_rectangle hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht hNonzero)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      frame_monodromy_eq_one_below hC hk S u (admissible_of_isolating_rectangle hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht hNonzero)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem frame_jump_independent_of_rectangle {k d : ℕ} (hC : FrameMonodromyProps) (hk : 0 < k) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : IsIsolatingRectangle u β a b h h') (hi₂ : IsIsolatingRectangle u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : IsIsolatingRectangle u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with hNonzero | ⟨ht, htne⟩
    · exact Or.inl hNonzero
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [frame_jump_eq_of_nested_rectangles hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    frame_jump_eq_of_nested_rectangles hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem frame_action_single_column {k d : ℕ} (hW : wordActionLaws) (hC : FrameMonodromyProps) (hk : 0 < k) (R : RootTrackingData (d + 2))
    (S : Frame k (d + 2)) (u : Good k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (hNotSeparable : ∀ i, ¬(u.1.F (R.y u.degreeSteps i)).Separable)
    (hε : ∀ i a b h h', IsIsolatingRectangle u.1 (R.y u.degreeSteps i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = edgeSwap (ε i))
    (hIsolatingAway : ∀ β : ℂ, (∀ i, β ≠ R.y u.degreeSteps i) → ∀ a b h h', IsIsolatingRectangle u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : IsSeparableRectangle u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = walkEndpoint ε v (subsetWord (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have hActionOne : ∀ w, walkEndpoint ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have hActionMul : ∀ w g g', walkEndpoint ε w (g * g') = walkEndpoint ε (walkEndpoint ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have hActionGen : ∀ w i, walkEndpoint ε w (gen i) = edgeSwap (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.degreeSteps) := fun i j hij =>
    (R.sorted u.degreeSteps).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.degreeSteps i).re = (R.y u.degreeSteps j).re → (R.y u.degreeSteps i).im < (R.y u.degreeSteps j).im →
      i < j := fun i j hReEq15 hImLt3 =>
    (R.sorted u.degreeSteps).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hReEq15, hImLt3⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.degreeSteps i ∈ O := fun i O => by simp [RootTrackingData.at]
  have hSimplexIff : ∀ T : ℂ, IsSeparableAt u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [IsSeparableAt, Complex.eta]
  have hReEqX : ∀ i, (R.y u.degreeSteps i).re ∈ Ioo a b → (R.y u.degreeSteps i).re = x :=
    fun i hi => hcol _ (hNotSeparable i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, IsSeparableRectangle u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = walkEndpoint ε v (subsetWord (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have hFinite58 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero hFinite58).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' hImLt3 => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', hImLt3⟩
      rw [hemp] at this
      exact this
    have hImLowerBound : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT hReEq15
      have hx' := hcol T hT hReEq15
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re hReEq15
        rw [← he, hSimplexIff] at hr
        exact absurd hr hT
      · exact hg
    rw [frame_monodromy_eq_one_below hC hk S u.1 hadm hImLowerBound]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (hNotSeparable i) (hReEqX i hi)
    rw [hP, empty_eq_one, hActionOne]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with hCEq
    have hFinite58 : C.Finite := hfin.subset fun T hT => hT.1
    have hCNonempty : C.Nonempty := by
      rw [← Set.ncard_pos hFinite58, hn]
      omega
    obtain ⟨β, hBetaMem, hBetaMax⟩ := hFinite58.toFinset.exists_max_image Complex.im (by simpa using hCNonempty)
    rw [Set.Finite.mem_toFinset] at hBetaMem
    have hImLeBeta : ∀ T ∈ C, T.im ≤ β.im := fun T hT => hBetaMax T (by simpa using hT)
    obtain ⟨gapBound, hBetaAux17, hGapSpec⟩ := hBetaMem
    obtain ⟨δ, hδ, hSeparated6⟩ := exists_isolating_radius (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have hgLtBeta : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT hNonzero
      by_contra hControl4
      push Not at hControl4
      have hle := hImLeBeta T hT
      have heq : T.im = β.im := hSeparated6 _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact hNonzero (Complex.ext (by rw [hT.2.1, hBetaAux17]) heq)
    have hiso : IsIsolatingRectangle u.1 β a b g h := by
      refine ⟨by rw [hBetaAux17]; exact hx, ⟨hgLtBeta, hGapSpec⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨hReLe7, hImLe7⟩, hDifference2⟩
      · exact ht (hxx.trans hBetaAux17.symm)
      · rcases hImLe7.lt_or_eq with hImLe7 | hImLe7
        · have hPointMemC : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, hImLe7⟩
          have := hbelow _ hPointMemC (fun he => hDifference2 (by rw [← he]; rfl))
          exact absurd hReLe7 (not_le.2 this)
        · subst hImLe7
          exact hs (hadm.2.2 x' hx')
    have hAdmissibleExt2 : IsSeparableRectangle u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := hSeparated6 g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have hSetEqDiff : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, hCEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, hNonzero⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT hNonzero⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [hSetEqDiff, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨gapBound, hBetaAux17, hGapSpec⟩), hn]
      simp
    have hInd := ih g hAdmissibleExt2 hng
    have hMonodromySplit : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.degreeSteps j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.degreeSteps j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.degreeSteps j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hReEq15, hImLt3⟩
        by_cases hj : R.y u.degreeSteps j = β
        · exact Or.inr hj
        · exact Or.inl ⟨hReEq15, hbelow _ ⟨hNotSeparable j, hReEqX j hReEq15, hImLt3⟩ hj⟩
      · rintro (⟨hReEq15, hImLt3⟩ | hj)
        · exact ⟨hReEq15, by linarith⟩
        · rw [hj, hBetaAux17]
          exact ⟨hx, hGapSpec⟩
    by_cases hDistinct2 : ∃ i, β = R.y u.degreeSteps i
    · obtain ⟨i, hi⟩ := hDistinct2
      have hτ := hε i a b g h (hi ▸ hiso)
      have hAtEq : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have hIndexLt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [hReEqX p hp.1, ← hi, hBetaAux17]
        · rw [← hi]
          linarith [hp.2]
      rw [hMonodromySplit, Perm.mul_apply, hτ, hInd, hAtEq, ordered_prod_union_of_lt _ _ hIndexLt, ordered_prod_singleton, hActionMul, hActionGen]
    · push Not at hDistinct2
      have hτ := hIsolatingAway β hDistinct2 a b g h hiso
      have hAtEq : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => hDistinct2 j hj.symm)
      rw [hMonodromySplit, hτ, one_mul, hInd, hAtEq]

private theorem frame_action_eq_ordered_prod_action {k d : ℕ} (hW : wordActionLaws) (hC : FrameMonodromyProps) (hk : 0 < k) (R : RootTrackingData (d + 2))
    (S : Frame k (d + 2)) (u : Good k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (hNotSeparable : ∀ i, ¬(u.1.F (R.y u.degreeSteps i)).Separable)
    (hε : ∀ i a b h h', IsIsolatingRectangle u.1 (R.y u.degreeSteps i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = edgeSwap (ε i))
    (hIsolatingAway : ∀ β : ℂ, (∀ i, β ≠ R.y u.degreeSteps i) → ∀ a b h h', IsIsolatingRectangle u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : IsSeparableRectangle u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = walkEndpoint ε v (subsetWord (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have hNotSimplex : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬IsSeparableAt u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [IsSeparableAt] using hr)
  have hFiniteReal : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, IsSeparableRectangle u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = walkEndpoint ε v (subsetWord (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (hFiniteReal b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply frame_monodromy_eq_one_below hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact hNotSimplex T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact hNotSimplex T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [RootTrackingData.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (hNotSeparable i) hi.1
    rw [hM, hP, empty_eq_one, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have hNonzero : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, hxMem, hxMax⟩ := Set.exists_max_image _ id (hFiniteReal b) hNonzero
    have hxab : x ∈ Ioo a b := hxMem.1
    obtain ⟨δ, hδ, hSeparated6⟩ := exists_isolating_radius (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have hMinLeGap := min_le_right δ (x - a)
    have hMinPos : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have hReNeC : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := hSeparated6 T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have hSimplexAtC : ∀ t, IsSeparableAt u.1 c t := fun t => by
      by_contra hr
      exact hReNeC ⟨c, t⟩ hr rfl
    have hadm₁ : IsSeparableRectangle u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, hSimplexAtC t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : IsSeparableRectangle u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨hSimplexAtC t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT hReEq15
      have hReNeB : T.re ≠ b := fun he => hNotSimplex T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := hxMax _ ⟨⟨hac.trans_le hReEq15.1, lt_of_le_of_ne hReEq15.2 hReNeB⟩, T, hT, rfl⟩
      exact hSeparated6 T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hReEq15.1])
    have hSetEqIoo : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, hNonzero⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra hContra13
        replace hContra13 := not_lt.1 hContra13
        have hle : T.re ≤ x := hxMax _ ⟨hy, T, hT, rfl⟩
        exact hNonzero (hSeparated6 _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [hSetEqIoo, Set.ncard_sdiff_singleton_of_mem hxMem, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [RootTrackingData.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have hNonzero := hReNeC _ (hNotSeparable i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne hNonzero with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [RootTrackingData.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.degreeSteps).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      frame_action_single_column hW hC hk R S u ε hNotSeparable hε hIsolatingAway hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, ordered_prod_union_of_lt _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem edge_labeling_of_local_cycles : EdgeLabelingStep := by
  intro hP hPl hC hO k d R S u hk
  have hW : wordActionLaws := hP.walkTrace
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.HasLocalBranchCount β k := hU.2.2.2.1
  have hProdRoots : monicPolyOfCoeffs u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.degreeSteps i)) := R.prod u.degreeSteps
  have hSimpleRoot : ∀ i, (monicPolyOfCoeffs u.1.2).rootMultiplicity (R.y u.degreeSteps i) = 1 := by
    intro i
    have hr : (monicPolyOfCoeffs u.1.2).IsRoot (R.y u.degreeSteps i) := by
      rw [hProdRoots, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.degreeSteps i)
    omega
  have hMultiplicityZero : ∀ β : ℂ, (∀ i, β ≠ R.y u.degreeSteps i) → (monicPolyOfCoeffs u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [hProdRoots, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have hNotSeparable : ∀ i, ¬(u.1.F (R.y u.degreeSteps i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.degreeSteps i)
    have := local_branch_count_unique hn (hsep _ hs)
    rw [hSimpleRoot i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.degreeSteps i) → u.1.HasLocalBranchCount β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [hMultiplicityZero β hβ] at hsum
      simpa [← hsum] using hn
  have hCycleCard : ∀ β a b h h', IsIsolatingRectangle u.1 β a b h h' →
      u.1.HasLocalBranchCount β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have hIsolatingAway : ∀ β : ℂ, (∀ i, β ≠ R.y u.degreeSteps i) → ∀ a b h h', IsIsolatingRectangle u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    eq_one_of_cycle_count_eq_card _ (local_branch_count_unique (hCycleCard β a b h h' hi) (hnon β hβ))
  have hEdgeExists : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', IsIsolatingRectangle u.1 (R.y u.degreeSteps i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = edgeSwap e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := exists_local_data2 u.1 hfin (R.y u.degreeSteps i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.degreeSteps i)
    rw [hSimpleRoot i] at hsum
    have hc := local_branch_count_unique (hCycleCard _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      eq_swap_of_cycle_count_add_one (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← frame_jump_independent_of_rectangle hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using hEdgeExists
  refine ⟨ε, ⟨hdiag, ?_⟩, hNotSeparable, fun a b h v hadm => frame_action_eq_ordered_prod_action hW hC hk R S u ε hNotSeparable hε hIsolatingAway hfin hadm v⟩
  have hEventuallyBound : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.degreeSteps i).re| < a ∧ (R.y u.degreeSteps i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, hRootsBound⟩ := ((S.top u.1).and hEventuallyBound).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = walkEndpoint ε v (subsetWord Finset.univ) := by
    intro v
    rw [frame_action_eq_ordered_prod_action hW hC hk R S u ε hNotSeparable hε hIsolatingAway hfin hadm v]
    congr 2
    ext i
    have := hRootsBound i
    simp only [RootTrackingData.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have hPowerAction : ∀ (n : ℕ) v, walkEndpoint ε v (subsetWord Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [hPowerAction, hn]⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
