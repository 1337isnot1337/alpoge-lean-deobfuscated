/- Reading edition
Proves probability bounds and uniform-averaging estimates for local random variables,
then builds renamings and independent uniform couplings from total-variation bounds,
conditioning changes with 2P(L ≠ L') loss, and fresh-coordinate realizations.
-/

module

public import P.AdditionalResults.S.SevenModuleAggregateImport

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {Γ Δ Θ : Type}

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg
theorem prob_le_one2 (A : SampleDomain → Prop) : prob A ≤ 1 := measureReal_le_one
theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := measureReal_mono h
theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B := congrArg prob (funext fun ω => propext (h ω))
theorem prob_eq_zero_of_impossible {A : SampleDomain → Prop} (h : ∀ ω, ¬A ω) : prob A = 0 := by
  rw [prob, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prob_true : prob (fun _ => True) = 1 := by simp [prob]
theorem prob_not_le_of_imp {A B : SampleDomain → Prop} {τ : ℝ} (hB : prob (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    prob (fun ω => ¬A ω) ≤ τ := (prob_mono fun ω => mt (h ω)).trans hB
theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : prob A ≤ prob B + prob C :=
  calc prob A ≤ prob fun ω => B ω ∨ C ω := prob_mono fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ prob B + prob C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem prob_le_add_prob_ne (Z Z' : SampleDomain → Γ) (P : Γ → Prop) :
    prob (fun ω => P (Z ω)) ≤ prob (fun ω => P (Z' ω)) + prob fun ω => Z ω ≠ Z' ω :=
  event_measure_le_add_of_imp_or fun _ h h' => not_not.1 h' ▸ h
theorem abs_prob_sub_le_prob_ne (Z Z' : SampleDomain → Γ) (P : Γ → Prop) :
    |prob (fun ω => P (Z ω)) - prob fun ω => P (Z' ω)| ≤ prob fun ω => Z ω ≠ Z' ω := by
  have h := prob_le_add_prob_ne Z' Z P
  rw [prob_congr (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [prob_le_add_prob_ne Z Z' P], by linarith⟩

theorem loc_comp_binary {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.pair2 h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : SampleDomain => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSet_of_loc {A : SampleDomain → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem prob_split_of_loc (A : SampleDomain → Prop) {B : SampleDomain → Prop} (hB : Loc B) :
    prob A = prob (fun ω => A ω ∧ B ω) + prob fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSet_of_loc hB)).symm
theorem prob_eq_sum_over_fibers {A : SampleDomain → Prop} {W : SampleDomain → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    prob A = ∑ w ∈ s, prob fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [prob, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ hwNe => Set.disjoint_left.2 fun ω h h' => hwNe (h.2.symm.trans h'.2)
  · exact fun w _ => measurableSet_of_loc (loc_comp_binary hA hW fun a b => a ∧ b = w)
theorem exists_common_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ DependsOn Z' (I : Set CoordSlot) :=
  let ⟨I, hI⟩ := h.pair2 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem indep_const_unit {Z : SampleDomain → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, loc_const _, fun _ _ => by simp [prob]⟩
theorem indep_of_determined_left {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indep_of_determined_right {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem prob_and_eq_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    prob (fun ω => P (Z ω) ∧ Z' ω = z) = prob (fun ω => P (Z ω)) * prob fun ω => Z' ω = z := by
  simpa using (indep_of_determined_left h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem prob_eq_average_of_indep_uniform [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    prob (fun ω => P (Z ω) (E ω)) = 𝔼 c, prob fun ω => P (Z ω) c := by
  rw [prob_eq_sum_over_fibers (loc_comp_binary h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prob_congr (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    prob_and_eq_of_indep h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem prob_eq_average_indicator [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) (P : Γ → Prop) :
    prob (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [prob_eq_average_of_indep_uniform hE (indep_const_unit hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [prob, hc]
open Classical in
theorem prob_le_card_ratio_of_indep_uniform [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    prob (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.finite_range2.toFinset := fun ω => by simp
  have hTrueAux := prob_eq_sum_over_fibers (loc_const True) h.2.1 hs
  rw [prob_true] at hTrueAux
  rw [prob_eq_sum_over_fibers (loc_comp_binary h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), hTrueAux, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨omega, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [prob_congr (B := fun ω => P (Z omega) (E ω) ∧ Z ω = Z omega) fun ω => and_congr_left fun e => by rw [e],
    prob_and_eq_of_indep h, prob_eq_average_indicator hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact prob_nonneg _
  · exact hm omega

open Classical in
theorem exists_renaming_of_joint_prob_bound {Z : SampleDomain → Δ} {V V' : SampleDomain → Γ} (hDataZ : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), prob (fun ω => (Z ω, V ω) ∈ A) - prob (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : RenamingGroup, rename2 k Z = Z ∧ prob (fun ω => rename2 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := exists_common_support (hDataZ.pair2 hV) (hDataZ.pair2 hV')
  obtain ⟨g, -, hg⟩ := exists_renaming_mismatch_le hI hI' h
  obtain ⟨good, hGoodEq⟩ : ∃ good : SampleDomain → Prop, good = fun ω => rename2 g (pair2 Z V) ω = pair2 Z V' ω := ⟨_, rfl⟩
  have hGoodLoc : Loc good := hGoodEq ▸ loc_comp_binary ((hDataZ.pair2 hV).rename2 g) (hDataZ.pair2 hV') Eq
  set goodPullback : SampleDomain → Prop := rename2 g⁻¹ good
  have hPullbackLoc : Loc goodPullback := hGoodLoc.rename2 g⁻¹
  have move : ∀ P : Δ × Γ → Prop, prob (fun ω => P (Z ω, V' ω) ∧ good ω) = prob fun ω => P (Z ω, V ω) ∧ goodPullback ω := by
    intro P
    rw [← prob_rename g⁻¹ (loc_comp_binary (hDataZ.pair2 hV') hGoodLoc fun c b => P c ∧ b)]
    refine prob_congr fun ω => and_congr_left fun e => ?_
    have e' : pair2 Z V (g.1.symm (g.1 ω)) = pair2 Z V' (g.1 ω) := by
      rw [hGoodEq] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : SameLaw (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if goodPullback ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := prob_split_of_loc (fun ω => Z ω = z) hGoodLoc
      have h₂ := prob_split_of_loc (fun ω => Z ω = z) hPullbackLoc
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (loc_comp_binary (hDataZ.pair2 hV') hGoodLoc fun c b => (c.1, if b then some c.2 else none))
    (loc_comp_binary (hDataZ.pair2 hV) hPullbackLoc fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have hBadProbLeTau : prob (fun ω => ¬goodPullback ω) ≤ τ := (prob_rename g⁻¹ (hGoodLoc.comp Not)).trans_le (hGoodEq ▸ hg)
  refine prob_not_le_of_imp hBadProbLeTau fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show goodPullback ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem exists_indep_uniform_of_tv_bound [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → Δ} {V : SampleDomain → Γ} (hDataZ : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), prob (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, prob fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := exists_uniform_indep Γ hDataZ
  obtain ⟨k, hk, hτ⟩ := exists_renaming_of_joint_prob_bound hDataZ hV hE.1 (τ := τ) fun A => by
    rw [prob_eq_average_of_indep_uniform hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨rename2 k E, hE.rename2 k, hk ▸ hi.rename2 k, hτ⟩

theorem exists_indep_of_conditioning_change [Fintype Γ] [Nonempty Γ] {L L' : SampleDomain → Δ} {V E : SampleDomain → Γ} (hL : Loc L) (hV : Loc V)
    (hE : Uniform2 E) (hi : Indep E L') : ∃ E' : SampleDomain → Γ, Uniform2 E' ∧ Indep E' L ∧
      prob (fun ω => E' ω ≠ V ω) ≤ prob (fun ω => E ω ≠ V ω) + 2 * prob fun ω => L ω ≠ L' ω := by
  refine exists_indep_uniform_of_tv_bound hL hV fun A => ?_
  have h₁ : prob (fun ω => (L ω, V ω) ∈ A) ≤ prob (fun ω => (L' ω, V ω) ∈ A) + prob fun ω => L ω ≠ L' ω :=
    event_measure_le_add_of_imp_or fun _ h h' => not_not.1 h' ▸ h
  have h₂ : prob (fun ω => (L' ω, V ω) ∈ A) ≤ prob (fun ω => (L' ω, E ω) ∈ A) + prob fun ω => E ω ≠ V ω :=
    event_measure_le_add_of_imp_or fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, prob fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((prob fun ω => (L ω, c) ∈ A) + prob fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => event_measure_le_add_of_imp_or fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [prob_eq_average_of_indep_uniform hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem exists_independent_fresh_realization [Fintype Γ] {Z : SampleDomain → Δ} {V E₀ : SampleDomain → Γ} (hV : Loc V) (h₀ : Uniform2 E₀) (hi : Indep E₀ Z)
    (I : Finset CoordSlot) : ∃ (E : SampleDomain → Γ) (U : Finset CoordSlot), Disjoint I U ∧ Uniform2 E ∧ Indep E Z ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob (fun ω => E₀ ω ≠ V ω) ∧ determinedBy E (pair2 (pair2 Z V) (restrictTo U)) := by
  have hW := hi.2.1.pair2 hV
  have hc : condIndep (pair2 Z V) E₀ (pair2 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | hcNe
    · rw [prob_congr (B := fun ω => E₀ ω = z ∧ pair2 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [prob_eq_zero_of_impossible fun ω h => hcNe (h.1.symm.trans h.2.2),
        prob_eq_zero_of_impossible (A := fun ω => pair2 Z V ω = c ∧ pair2 Z V ω = e) fun ω h => hcNe (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.exists_renaming_fresh_coords (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have hRenameZEq : rename2 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hRenameVEq : rename2 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨rename2 g E₀, U, hU.mono_left Finset.subset_union_left, h₀.rename2 g, hRenameZEq ▸ hi.rename2 g, ?_, hf⟩
  rw [← prob_rename g (loc_comp_binary h₀.1 hV Ne)]
  exact prob_mono fun ω h e => h (e.trans (congrFun hRenameVEq ω))

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
