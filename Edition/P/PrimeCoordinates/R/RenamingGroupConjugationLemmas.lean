/- Reading edition
Proves that jointly distributed local variables are conjugate under renamings, builds
involutive index swaps relocating finite supports, and shows dependence sets transform
accordingly under these swaps.
-/

module

public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

import P.Auxiliary.A.AgreementSetoidsAndRenamings
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I : Set CoordSlot))
    (hl : ApproxEqualJointLaws Z Z') : ∃ g : RenamingGroup, Renaming g.1 I ∧ rename2 g Z = Z' := by
  classical
  obtain ⟨g, hg, hRenameSpec⟩ :=
    exists_renaming_of_fiberCount_eq I Z Z' (dependsOn_iff_kerOn.1 h) (dependsOn_iff_kerOn.1 h') fun c => by
    have h := (Locality.prob_eq_local_prob h (· = c)).symm.trans
      ((hl c).trans (Locality.prob_eq_local_prob h' (· = c)))
    rw [FiniteEntropy.prob, FiniteEntropy.prob, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (hRenameSpec _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') (hl : ApproxEqualJointLaws Z Z') :
    ∃ g : RenamingGroup, rename2 g Z = Z' :=
  (Locality.exists_common_dependence h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace Locality

theorem conj_pair {Z Y : SampleDomain → Γ} {Z' Y' : SampleDomain → Δ} (h : Loc (pair2 Z Z')) (h' : Loc (pair2 Y Y'))
    (hl : ApproxEqualJointLaws (pair2 Z Z') (pair2 Y Y')) : ∃ g : RenamingGroup, rename2 g Z = Y ∧ rename2 g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem exists_perm_mismatch_eq_prob_diff {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    FiniteEntropy.prob (fun x => f x ≠ f' (e x)) = FiniteEntropy.prob (fun x => f x ∈ A) - FiniteEntropy.prob fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← uniform_prob_equiv e (fun x => f' x ∈ f '' _)]
  simp only [FiniteEntropy.prob, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end Locality

theorem exists_renaming_mismatch_le {Z Z' : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I : Set CoordSlot)) {ε : ℝ}
    (hl : ∀ A : Set Γ, prob (fun ω => Z ω ∈ A) - prob (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : RenamingGroup, Renaming g.1 I ∧ prob (fun ω => rename2 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := Locality.exists_perm_mismatch_eq_prob_diff
    (fun b : Locality.localConfig I => Z (extend2 I b)) (fun b => Z' (extend2 I b))
  obtain ⟨g, hg, hRestrictEquiv⟩ := exists_renaming_of_perm I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have hRestrictSymm : ∀ ω, restrictTo I (g.symm ω) = e.symm (restrictTo I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (hRestrictEquiv _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (prob fun ω => rename2 ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      prob fun ω => Z (extend2 I (e.symm (restrictTo I ω))) ≠ Z' (extend2 I (restrictTo I ω)) :=
    Locality.prob_congr fun ω => by
      rw [← hRestrictSymm, Locality.apply_extend_restrict h, Locality.apply_extend_restrict h']
      exact Iff.rfl
  have hA := hl A
  rw [Locality.prob_eq_local_prob h (· ∈ A), Locality.prob_eq_local_prob h' (· ∈ A), ← he,
    ← Locality.uniform_prob_equiv e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, Locality.prob_uniform_pred (coordinate_restriction_nondegenerate I)
    (fun b => Z (extend2 I (e.symm b)) ≠ Z' (extend2 I b))]

theorem exists_renaming_conditional_perm [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : RenamingGroup, rename2 g E = (fun ω => e (Z ω) (E ω)) ∧ rename2 g Z = Z :=
  let ⟨hRenamed, hIndep5⟩ := Indep.shearMatrix hE h e
  Locality.conj_pair (Loc.pair2 h.1 h.2.1) (Loc.pair2 hIndep5.1 hIndep5.2.1)
    (Locality.same_law_pair_of_indep h hIndep5 (Locality.same_law_of_nondegenerate hE hRenamed) fun _ => rfl)

theorem Renaming.rename_eq_of_disjoint {g : RenamingGroup} {I J : Finset CoordSlot} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (J : Set CoordSlot)) : rename2 g Z = Z :=
  funext fun ω => hDataZ fun n hn =>
    congrFun (show _ = _ from h.inv2.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace Locality

theorem permute_sample_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : SampleDomain) (n : CoordSlot) :
    (permuteSample τ).symm ω n = ω (permuteIndex τ n) := rfl

theorem permute_sample_symm_eq_of_involutive {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteIndex τ (permuteIndex τ n) = n) :
    (permuteSample τ).symm = permuteSample τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [permute_sample_symm_apply]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : CoordSlot))).symm).symm

theorem renaming_of_involutive_permutation {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteIndex τ (permuteIndex τ n) = n)
    {S : Finset CoordSlot} (fix : ∀ n ∉ S, permuteIndex τ n = n) : Renaming (permuteSample τ) S := by
  rw [← permute_sample_symm_eq_of_involutive inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold AuxiliaryTheory.agreeOff
    rw [Setoid.ker_def]
    funext n
    rw [permute_sample_symm_apply]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold AuxiliaryTheory.agreeOn at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : permuteIndex τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [permute_sample_symm_apply, permute_sample_symm_apply]
    exact congrFun h ⟨_, hmem⟩

end Locality

private theorem exists_pos_bound_snd (I : Finset CoordSlot) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : CoordSlot => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : CoordSlot => n.2) hn)⟩

private noncomputable def swapShiftIndex (I : Finset CoordSlot) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem exists_swap_shift_by (I : Finset CoordSlot) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : RenamingGroup, isInvolutiveSwap g I (I.image (fun n : CoordSlot => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (swapShiftIndex I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [swapShiftIndex, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [swapShiftIndex, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : CoordSlot, permuteIndex τ (permuteIndex τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : CoordSlot => (n.1, n.2 + d)) → permuteIndex τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show swapShiftIndex I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [swapShiftIndex, show ((n.1, n.2) : CoordSlot) ∉ I from h1, h3, ite_false]
  refine ⟨⟨permuteSample τ, ⟨_, Locality.renaming_of_involutive_permutation hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show swapShiftIndex I d n.1 n.2 = n.2 + d
  simp only [swapShiftIndex, show ((n.1, n.2) : CoordSlot) ∈ I from hn, ite_true]

theorem isInvolutiveSwap.renaming {g : RenamingGroup} {I I' : Finset CoordSlot} (h : isInvolutiveSwap g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ Locality.renaming_of_involutive_permutation hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    Locality.permute_sample_symm_eq_of_involutive hτ]

theorem exists_involutive_swap_disjoint (I J : Finset CoordSlot) :
    ∃ (g : RenamingGroup) (I' : Finset CoordSlot), Disjoint I' (I ∪ J) ∧ isInvolutiveSwap g I I' := by
  obtain ⟨N, -, hlt⟩ := exists_pos_bound_snd (I ∪ J)
  obtain ⟨g, hg⟩ := exists_swap_shift_by I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem isInvolutiveSwap.depends_on_rename {g : RenamingGroup} {I I' J : Finset CoordSlot} (h : isInvolutiveSwap g I I') (hIndexJ : Disjoint J (I ∪ I'))
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z ((J ∪ I : Finset CoordSlot) : Set CoordSlot)) :
    DependsOn (rename2 g Z) ((J ∪ I' : Finset CoordSlot) : Set CoordSlot) := by
  obtain ⟨τ, hg, -, hTauSpec, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine hDataZ fun n hn => ?_
  rw [Locality.permute_sample_symm_apply, Locality.permute_sample_symm_apply]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 hIndexJ hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (hTauSpec ▸ Finset.mem_image_of_mem _ hn)

private theorem depends_on_rename_of_swap {g : RenamingGroup} {I I' : Finset CoordSlot} (h : isInvolutiveSwap g I I')
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z ↑I) : DependsOn (rename2 g Z) ↑I' := by
  simpa using isInvolutiveSwap.depends_on_rename h (J := ∅) (by simp) (by simpa using hDataZ)

theorem Locality.exists_rename_depends_on_disjoint {Z : SampleDomain → Γ} (h : Loc Z) (J : Finset CoordSlot) :
    ∃ (g : RenamingGroup) (I' : Finset CoordSlot), Disjoint J I' ∧ DependsOn (rename2 g Z) (I' : Set CoordSlot) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_involutive_swap_disjoint I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    depends_on_rename_of_swap hg hI⟩

theorem mutuallyIndep.exists_injective_variable_code {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α}
    (h : mutuallyIndep Z) : ∃ (g : RenamingGroup) (I : σ → Finset CoordSlot), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (rename2 g (Z α)) (I α : Set CoordSlot) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := exists_pos_bound_snd (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset CoordSlot := fun α =>
    (Finset.univ.biUnion K).image fun n : CoordSlot => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => exists_swap_shift_by (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have hRenamedDependsOn : ∀ α, DependsOn (rename2 (g' α) (Z α)) ↑(I α) := fun α => depends_on_rename_of_swap (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β hNe =>
    Finset.disjoint_left.2 fun x hα hβ => hNe (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := Locality.joint_indep_of_disjoint_supports hRenamedDependsOn hdisj
  have hJointRename : ApproxEqualJointLaws (fun ω α => Z α ω) (fun ω α => rename2 (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => Locality.same_law_of_action (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.stack h.1) (Loc.stack hindep.1) hJointRename
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : rename2 g (Z α) = rename2 (g' α) (Z α)) ▸ hRenamedDependsOn α⟩

end AuxiliaryTheory.PrimeCoordinates
