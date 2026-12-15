/- Reading edition
Derives probability and independence identities for local variables and constructs
renamings and independent uniform approximations from bounds on joint event probabilities.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability
open Locality

variable {Γ Δ Θ : Type}

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := Locality.prob_nonneg A
theorem prob_le_one2 (A : SampleDomain → Prop) : prob A ≤ 1 := Locality.prob_le_one2 A
theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono fun ω => h ω
theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B := Locality.prob_congr h
theorem prob_eq_zero_of_impossible {A : SampleDomain → Prop} (h : ∀ ω, ¬A ω) : prob A = 0 := prob_eq_zero h
theorem prob_true : prob (fun _ => True) = 1 := prob_eq_one fun _ => trivial
theorem prob_not_le_of_imp {A B : SampleDomain → Prop} {τ : ℝ} (hB : prob (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    prob (fun ω => ¬A ω) ≤ τ :=
  (prob_mono fun ω hA hB => hA (h ω hB)).trans hB
theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : prob A ≤ prob B + prob C :=
  (prob_mono (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem prob_le_add_prob_ne (Z Z' : SampleDomain → Γ) (P : Γ → Prop) :
    prob (fun ω => P (Z ω)) ≤ prob (fun ω => P (Z' ω)) + prob fun ω => Z ω ≠ Z' ω :=
  event_measure_le_add_of_imp_or fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem abs_prob_sub_le_prob_ne (Z Z' : SampleDomain → Γ) (P : Γ → Prop) :
    |prob (fun ω => P (Z ω)) - prob fun ω => P (Z' ω)| ≤ prob fun ω => Z ω ≠ Z' ω := by
  have h₁ := prob_le_add_prob_ne Z Z' P
  have h₂ := prob_le_add_prob_ne Z' Z P
  rw [prob_congr (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem loc_comp_binary {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.pair2 h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : SampleDomain => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSet_of_loc {A : SampleDomain → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  Locality.measurableSet_of_loc h
theorem prob_split_of_loc (A : SampleDomain → Prop) {B : SampleDomain → Prop} (hB : Loc B) :
    prob A = prob (fun ω => A ω ∧ B ω) + prob fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSet_of_loc hB)).symm
theorem prob_eq_sum_over_fibers {A : SampleDomain → Prop} {W : SampleDomain → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : prob A = ∑ w ∈ s, prob fun ω => A ω ∧ W ω = w :=
  (sum_prob_eq_and_eq_prob hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => prob_congr fun _ => and_comm)
theorem exists_common_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ DependsOn Z' (I : Set CoordSlot) :=
  exists_common_dependence h h'

theorem indep_const_unit {Z : SampleDomain → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, loc_const (), fun c z => ?_⟩
  rw [prob_eq_one (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact prob_congr fun _ => and_iff_left (Subsingleton.elim _ _)
theorem indep_of_determined_left {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z) :
    Indep Y Z' := h.mono hY (factors_through_self Z')
theorem indep_of_determined_right {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z') :
    Indep Z Y := h.mono (factors_through_self Z) hY
theorem prob_and_eq_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    prob (fun ω => P (Z ω) ∧ Z' ω = z) = prob (fun ω => P (Z ω)) * prob fun ω => Z' ω = z :=
  prob_and_eq_mul_of_indep h P (· = z)
theorem prob_eq_average_of_indep_uniform [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : prob (fun ω => P (Z ω) (E ω)) = 𝔼 c, prob fun ω => P (Z ω) c := by
  rw [prob_eq_sum_over_fibers (loc_comp_binary h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prob_congr (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], prob_and_eq_of_indep h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem prob_eq_average_indicator [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) (P : Γ → Prop) :
    prob (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [prob_eq_average_of_indep_uniform hE (indep_const_unit hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [prob_eq_one fun _ => hc, prob_eq_zero fun _ => hc]
open Classical in
theorem prob_le_of_card_filter_le2 [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    prob (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := exists_finset_range h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [prob_eq_average_of_indep_uniform hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (prob_pred_eq_sum h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * prob fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_projections_eq_self h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (prob_nonneg _)

open Classical in
private theorem exists_fiber_preserving_coupling_perm {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      FiniteEntropy.prob (fun x => f x ≠ f' (e x)) =
        FiniteEntropy.prob (fun x => (k x, f' x) ∈ A) - FiniteEntropy.prob fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have hDisjointFilter : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← uniform_prob_equiv e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold FiniteEntropy.prob
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint hDisjointFilter).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem exists_renaming_of_joint_prob_bound {Z : SampleDomain → Δ} {V V' : SampleDomain → Γ} (hDataZ : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), prob (fun ω => (Z ω, V ω) ∈ A) - prob (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : RenamingGroup, rename2 k Z = Z ∧ prob (fun ω => rename2 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := hDataZ.pair2 (hV.pair2 hV')
  have hDependsZ : DependsOn Z (I : Set CoordSlot) := fun _ _ e => congrArg Prod.fst (hI e)
  have hDependsV : DependsOn V (I : Set CoordSlot) := fun _ _ e => congrArg (·.2.1) (hI e)
  have hVPrimeDepends : DependsOn V' (I : Set CoordSlot) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := exists_fiber_preserving_coupling_perm (fun x => Z (extend2 I x)) (fun x => V' (extend2 I x))
    fun x => V (extend2 I x)
  obtain ⟨g, hg, act⟩ := exists_renaming_of_perm I e
  let k : RenamingGroup := ⟨g, I, hg⟩
  have tg : ∀ ω, restrictTo I (g ω) = e (restrictTo I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← apply_extend_restrict hDependsZ (g ω), tg, ke, apply_extend_restrict hDependsZ]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set CoordSlot) := fun ω ω' eq => by
    have : restrictTo I ω = restrictTo I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [hVPrimeDepends eq, ← apply_extend_restrict hDependsV (g ω), ← apply_extend_restrict hDependsV (g ω'), tg, tg, this]
  have dA : ∀ W : SampleDomain → Γ, DependsOn W (I : Set CoordSlot) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set CoordSlot) :=
    fun W hDependsW _ _ e => congrArg (· ∈ A) (Prod.ext (hDependsZ e) (hDependsW e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => rename2 k V' ω ≠ V ω) = rename2 k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, prob_rename k ⟨I, dep⟩, prob_eq_local dep, prob_eq_local (dA V hDependsV), prob_eq_local (dA V' hVPrimeDepends), finiteProb,
    finiteProb, finiteProb, ← he]
  exact congrArg FiniteEntropy.prob (funext fun x => by rw [← apply_extend_restrict hDependsV (g _), tg, restrict_extend])
theorem exists_fresh_conditional_samples [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → Δ} {V : SampleDomain → Γ} (hDataZ : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      prob (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, prob fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := exists_nondegenerate_indep Γ hDataZ
  obtain ⟨k, hk, hτ⟩ := exists_renaming_of_joint_prob_bound hDataZ hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [prob_eq_average_of_indep_uniform u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨rename2 k E₀, u₀.rename2 k, hk ▸ i₀.rename2 k, hτ⟩
theorem exists_indep_of_conditioning_change [Fintype Γ] [Nonempty Γ] {L L' : SampleDomain → Δ} {V E : SampleDomain → Γ} (hL : Loc L)
    (hV : Loc V) (hE : Uniform2 E) (hi : Indep E L') : ∃ E' : SampleDomain → Γ, Uniform2 E' ∧ Indep E' L ∧
      prob (fun ω => E' ω ≠ V ω) ≤ prob (fun ω => E ω ≠ V ω) + 2 * prob fun ω => L ω ≠ L' ω := by
  refine exists_fresh_conditional_samples hL hV fun A => ?_
  have h₁ := prob_le_add_prob_ne (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := event_measure_le_add_of_imp_or (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : prob (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, prob fun ω => (L ω, c) ∈ A) + prob fun ω => L ω ≠ L' ω := by
    rw [prob_eq_average_of_indep_uniform hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (prob fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (prob_le_add_prob_ne L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [prob_congr (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem exists_independent_fresh_realization [Fintype Γ] {Z : SampleDomain → Δ} {V E₀ : SampleDomain → Γ} (hV : Loc V) (h₀ : Uniform2 E₀)
    (hi : Indep E₀ Z) (I : Finset CoordSlot) :
    ∃ (E : SampleDomain → Γ) (U : Finset CoordSlot), Disjoint I U ∧ Uniform2 E ∧ Indep E Z ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob (fun ω => E₀ ω ≠ V ω) ∧ determinedBy E (pair2 (pair2 Z V) (restrictTo U)) := by
  have hP : Loc (pair2 Z V) := hi.2.1.pair2 hV
  obtain ⟨K, hK⟩ := id hP
  have cond : condIndep (pair2 Z V) E₀ (pair2 Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact prob_congr fun _ => by tauto
    · rw [prob_eq_zero_of_impossible (A := fun ω => pair2 Z V ω = c ∧ E₀ ω = z ∧ pair2 Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        prob_eq_zero_of_impossible (A := fun ω => pair2 Z V ω = c ∧ pair2 Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.exists_renaming_of_fiberCount_eq (factors_through_self _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have hFixZ : rename2 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : rename2 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨rename2 g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.rename2 g,
    hFixZ ▸ hi.rename2 g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact prob_rename g (loc_comp_binary h₀.1 hV (· ≠ ·))

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
