/- Reading edition
Establishes entropy and support laws for partition paths and proves that weighted disjoint
copies respect positive scaling, disjoint addition, and local renaming.
-/

module
public import P.Analytic.L.LibraryRootAggregator
public import P.Auxiliary.L.LocalRenamingPermutationGroups
import P.Auxiliary.P.PartitionEntropyBasicProperties
import P.Auxiliary.B.BoundedStepFunctionsAndPathJoining

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem entropy_eq_quotient_entropy (I : Finset N) (Y : ConfigPartition N) :
    partitionEntropy I Y = FiniteEntropy.H fun a : (n : I) → Fin (SizedIndex.size (n : N)) => Quotient.mk Y (extend2 I a) :=
  PartitionEntropy.entropy_eq_quotient_entropy I Y
theorem entropy_top (I : Finset N) : partitionEntropy I (⊤ : ConfigPartition N) = 0 := PartitionEntropy.entropy_top I
theorem entropy_antitone (I : Finset N) {Y Y' : ConfigPartition N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := PartitionEntropy.entropy_antitone I h
theorem entropy_nonneg2 (I : Finset N) (Y : ConfigPartition N) : 0 ≤ partitionEntropy I Y := (entropy_top I).symm.le.trans (entropy_antitone I le_top)
theorem eq_of_le_of_entropy_le {I : Finset N} {Y Y' : ConfigPartition N} (hY : Y.DependsOnlyOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' := PartitionEntropy.eq_of_le_of_entropy_le hY h e
theorem entropy_eq_of_support_subset {I I' : Finset N} (h : I ⊆ I') {Y : ConfigPartition N} (hY : Y.DependsOnlyOn I) : partitionEntropy I' Y = partitionEntropy I Y :=
  PartitionEntropy.entropy_eq_of_support_subset h hY
theorem entropy_inf_of_disjoint_support {I I' : Finset N} (h : Disjoint I I') {Y Y' : ConfigPartition N} (hY : Y.DependsOnlyOn I)
    (hY' : Y'.DependsOnlyOn I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := PartitionEntropy.entropy_inf_of_disjoint_support h hY hY'

namespace PartitionPath
open PartitionEntropy
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem AdaptedTo.mono2 (h : x.AdaptedTo I) (le : I ⊆ I') : x.AdaptedTo I' := PartitionPathRenaming.mono8 h le
theorem AdaptedTo.inter2 (h : x.AdaptedTo I) (h' : x.AdaptedTo I') : x.AdaptedTo (I ∩ I') := adapted_inter h h'
theorem exists_common_support {κ : Type} [Finite κ] (x : κ → PartitionPath N) (h : ∀ i, (x i).IsFinitelyAdapted) : ∃ I, ∀ i, (x i).AdaptedTo I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).mono2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem supported_F {Y : ConfigPartition N} (h : Y.DependsOnlyOn I) : (F Y).AdaptedTo I := by
  rw [filtration_eq_of_steps Y I]; exact (admissible_single_interval h 0 1 zero_le_one).adapted2
theorem supported_negative_step {Y : ConfigPartition N} (h : Y.DependsOnlyOn I) : (negStep Y I).AdaptedTo I := by
  rw [neg_step_eq_path_of_steps Y I]; exact (admissible_single_interval h (-1) 0 (by norm_num)).adapted2
theorem topPath_adapted : (zeroPath : PartitionPath N).AdaptedTo I := PartitionPathRenaming.topPath_adapted.mono2 (Finset.empty_subset I)
theorem admissible_F {Y : ConfigPartition N} (h : Y.DependsOnlyOn I) : (F Y).IsPosAdapted :=
  ⟨⟨I, supported_F h⟩, fun t ht => by simp [F, ht]⟩
theorem AdaptedTo.rescaleTime (h : x.AdaptedTo I) {ξ : ℝ} (hξ : 0 < ξ) : (x.rescaleTime ξ).AdaptedTo I := by
  rw [← path_of_steps_join_at h, scale_path_of_steps hξ]
  exact ((admissible_join_at h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).adapted2
theorem AdaptedTo.add (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') : (x.add x').AdaptedTo (I ∪ I') := by
  rw [add_eq_path_of_steps_inf h h' hd]; exact ((admissible_join_at h).inf2 (admissible_join_at h')).adapted2
theorem AdaptedTo.move (h : x.AdaptedTo I) {g : Equiv.Perm (Config N)} (h₁ : (agreeOn I).move g = agreeOn I')
    (h₂ : (agreeOff I).move g = agreeOff I') : (x.move g).AdaptedTo I' := by
  rw [← path_of_steps_join_at h, move_path_of_steps h₂]; exact ((admissible_join_at h).move h₁).adapted2
theorem IsFinitelyAdapted.move (h : x.IsFinitelyAdapted) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) : (x.move g).IsFinitelyAdapted := by
  obtain ⟨J, hJ⟩ := hg
  exact PartitionPathRenaming.is_adapted_move h ⟨J, hJ⟩ ⟨J, hJ.inv2⟩
theorem AdaptedTo.move_eq_of_disjoint_support (h : x.AdaptedTo I') {g : Equiv.Perm (Config N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show ConfigPartition.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.move_eq_of_disjoint_support hg hd (h.pos t ht)
  · rw [h.neg t ht, ConfigPartition.move_inf, Renaming.move_eq_of_disjoint_support hg hd (join_at_on x I' t), move_agree_off_of_disjoint hg hd]
theorem AdaptedTo.lift (h : x.AdaptedTo I) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) : (x.lift ϱ I).AdaptedTo I := by
  rw [eq_shifted_expansion]
  exact ((admissible_join_at h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).adapted2
theorem AdaptedTo.eventually_admissible_lift (h : x.AdaptedTo I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).IsPosAdapted := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ hGammaLe10
  refine ⟨⟨I, h.lift (le_of_max_le_left hGammaLe10)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right hGammaLe10]))
  simp only [PartitionPath.lift, ht, ↓reduceIte, PartitionPath.joinAt, hs, bot_sup_eq, agreeOn_inf_agreeOff]
theorem add_comm' (x x' : PartitionPath N) : x.add x' = x'.add x := by
  funext t; simp only [PartitionPath.add]; rw [sup_comm, inf_comm]
theorem add_zero2 (x : PartitionPath N) : x.add zeroPath = x := by
  funext t; simp only [PartitionPath.add, PartitionPathRenaming.top_path_apply]; split_ifs <;> simp
theorem scale_one (x : PartitionPath N) : x.rescaleTime 1 = x := by funext t; simp [PartitionPath.rescaleTime]
theorem scale_scale (ξ compositeMap : ℝ) (x : PartitionPath N) : (x.rescaleTime compositeMap).rescaleTime ξ = x.rescaleTime (ξ * compositeMap) := by
  funext t; simp only [PartitionPath.rescaleTime, div_div]
theorem scale_zero2 {ξ : ℝ} (hξ : 0 < ξ) : (zeroPath : PartitionPath N).rescaleTime ξ = zeroPath := by
  funext t; simp only [PartitionPath.rescaleTime, PartitionPathRenaming.top_path_apply, div_nonpos_iff_of_pos hξ]
theorem scale_add {ξ : ℝ} (hξ : 0 < ξ) (x x' : PartitionPath N) : (x.add x').rescaleTime ξ = (x.rescaleTime ξ).add (x'.rescaleTime ξ) := by
  funext t; simp only [PartitionPath.rescaleTime, PartitionPath.add, div_nonpos_iff_of_pos hξ]
theorem scale_transfer (g : Equiv.Perm (Config N)) (ξ : ℝ) (x : PartitionPath N) :
    (x.rescaleTime ξ).move g = (x.move g).rescaleTime ξ := rfl
theorem move_add (g : Equiv.Perm (Config N)) (x x' : PartitionPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [PartitionPath.move, PartitionPath.add]; split_ifs <;> simp only [ConfigPartition.move_sup, ConfigPartition.move_inf]
theorem move_zero (g : Equiv.Perm (Config N)) : (zeroPath : PartitionPath N).move g = zeroPath := by
  funext t; simp only [PartitionPath.move, PartitionPathRenaming.top_path_apply]; split_ifs <;> simp only [move_bot, move_top]
theorem move_F (g : Equiv.Perm (Config N)) (Y : ConfigPartition N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [PartitionPath.move, PartitionPath.F]; split_ifs <;> simp only [move_bot, move_top]
theorem AdaptedTo.lift_zero (h : x.AdaptedTo I) : x.lift 0 I = x := by
  rw [eq_shifted_expansion]; simp only [sub_zero]; exact path_of_steps_join_at h
theorem AdaptedTo.lift_lift (h : x.AdaptedTo I) (ϱ secondWeight : ℝ) : (x.lift ϱ I).lift secondWeight I = x.lift (ϱ + secondWeight) I := by
  rw [eq_shifted_expansion secondWeight I, eq_shifted_expansion ϱ I x, eq_shifted_expansion (ϱ + secondWeight) I x, join_at_path_of_steps fun t => join_at_on x I _]
  congr 1; funext t; simp only [sub_sub, add_comm secondWeight ϱ]
theorem lift_one_negative_step_top : (negStep ⊤ I).lift 1 I = (zeroPath : PartitionPath N) := by
  funext t
  simp only [PartitionPath.lift, PartitionPath.joinAt, PartitionPath.negStep, PartitionPathRenaming.top_path_apply]
  split_ifs <;> first | (exfalso; linarith) | (simp [agreeOn_inf_agreeOff]; done) |
    simpa using inf_agree_off_sup_agree_on (I := I) (Y := (⊤ : ConfigPartition N)) le_top
theorem lift_add_of_disjoint (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [add_eq_path_of_steps_inf h h' hd, eq_shifted_expansion ϱ (I ∪ I'), join_at_path_of_steps fun t => inf_on_union (join_at_on x I t) (join_at_on x' I' t),
    eq_shifted_expansion ϱ I x, eq_shifted_expansion ϱ I' x', add_path_of_steps (fun t => join_at_on x I _) (fun t => join_at_on x' I' _) hd]
theorem scale_lift {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).rescaleTime ξ = (x.rescaleTime ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [PartitionPath.rescaleTime, PartitionPath.lift, PartitionPath.joinAt, div_nonpos_iff_of_pos hξ, e]
theorem move_lift {g : Equiv.Perm (Config N)} (hg : Renaming g I) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [PartitionPath.move, PartitionPath.lift, PartitionPath.joinAt]
  split_ifs <;> simp only [ConfigPartition.move_inf, ConfigPartition.move_sup, (Renaming.agreeOn_move hg).1, (Renaming.agreeOn_move hg).2]

def sum2 {J : Type} (s : Finset J) (x : J → PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem sum_empty2 {J : Type} (x : J → PartitionPath N) : sum2 ∅ x = zeroPath := by
  funext t; simp only [sum2, Finset.sup_empty, Finset.inf_empty, PartitionPathRenaming.top_path_apply]
theorem sum_insert2 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → PartitionPath N) :
    sum2 (insert j s) x = (x j).add (sum2 s x) := by
  funext t; simp only [sum2, PartitionPath.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem disjoint_biUnion_of_insert {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem supported_sum_of_pairwise_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).AdaptedTo (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum2 s x).AdaptedTo (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty2]; exact topPath_adapted
  | insert j s hj ih =>
    rw [sum_insert2, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (disjoint_biUnion_of_insert hj hd)
private theorem sum_congr2 {J : Type} {s : Finset J} {x y : J → PartitionPath N} (h : ∀ j ∈ s, x j = y j) :
    sum2 s x = sum2 s y := by
  funext t; simp only [sum2]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem sum_zero2 {J : Type} (s : Finset J) : sum2 s (fun _ => (zeroPath : PartitionPath N)) = zeroPath := by
  funext t; simp only [sum2, PartitionPathRenaming.top_path_apply]; split_ifs <;> simp
private theorem sum_scale {J : Type} (s : Finset J) (x : J → PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    sum2 s (fun j => (x j).rescaleTime ξ) = (sum2 s x).rescaleTime ξ := by
  funext t; simp only [sum2, PartitionPath.rescaleTime, div_nonpos_iff_of_pos hξ]
private theorem sum_add2 {J : Type} (s : Finset J) (x y : J → PartitionPath N) :
    sum2 s (fun j => (x j).add (y j)) = (sum2 s x).add (sum2 s y) := by
  funext t; simp only [sum2, PartitionPath.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem scale_comm (ξ compositeMap : ℝ) (x : PartitionPath N) : (x.rescaleTime compositeMap).rescaleTime ξ = (x.rescaleTime ξ).rescaleTime compositeMap := by
  rw [scale_scale, scale_scale, mul_comm]
private theorem exists_renaming_sum_move {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (Config N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → PartitionPath N, (∀ j ∈ s, (x j).AdaptedTo (A j)) →
      sum2 s (fun j => (x j).move (g j)) = (sum2 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one2 _, fun x _ => by rw [sum_empty2, sum_empty2, PartitionPath.move_one]⟩
  | insert j s hj ih =>
    obtain ⟨g'', hgSpec, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := disjoint_biUnion_of_insert hj hd
    have hgJ := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (hgJ.mono Finset.subset_union_left).mul (hgSpec.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := supported_sum_of_pairwise_disjoint s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [sum_insert2, sum_insert2, e x fun i hi => hx i (by simp [hi]), PartitionPath.move_mul, move_add,
      hxj.move_eq_of_disjoint_support hgSpec hdj.symm, move_add,
      (hS.move (Renaming.agreeOn_move hgSpec).1 (Renaming.agreeOn_move hgSpec).2).move_eq_of_disjoint_support hgJ hdj]

end PartitionPath

structure ChainClosure (Q : PartitionPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsFinitelyAdapted
  zero : Q PartitionPath.zeroPath
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.rescaleTime ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.AdaptedTo I → x'.AdaptedTo I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsLocalRenaming g → Q (x.move g)
theorem chainClosure_importedChain : ChainClosure (PartitionPath.IsPosAdapted : PartitionPath N → Prop) where
  plus h := h.1
  zero := PartitionPath.admissible_F (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.rescaleTime hξ⟩, fun t ht =>
    h.2 _ ((PartitionEntropy.div_nonpos_iff_of_pos hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [PartitionPath.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [PartitionPath.move, h.2 t ht, PartitionEntropy.move_bot]⟩
theorem chainClosure_reachable : ChainClosure (PartitionPath.IsFinitelyAdapted : PartitionPath N → Prop) where
  plus h := h
  zero := ⟨∅, PartitionPath.topPath_adapted⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.rescaleTime hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace PartitionPath
variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
def listSum2 (l : List (PartitionPath CoordSlot)) : PartitionPath CoordSlot := l.foldr PartitionPath.add PartitionPath.zeroPath
theorem list_sum_of_fn_eq_sum {n : ℕ} (x : Fin n → PartitionPath CoordSlot) : listSum2 (List.ofFn x) = sum2 Finset.univ x := by
  induction n with
  | zero => simp [listSum2, sum_empty2]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (listSum2 (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, sum_insert2]
    congr 1; funext t; simp only [sum2, Finset.sup_map, Finset.inf_map]; rfl
theorem AdaptedTo.copyFiltration (h : x.AdaptedTo I) (c : ℕ) : (x.copyFiltration c).AdaptedTo (I.image (CoordSlot.copyIndex c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_renaming_realizing_copy c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem map_preserves_basepoint (c : ℕ) : (zeroPath : PartitionPath CoordSlot).copyFiltration c = zeroPath := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_realizing_copy c ∅
  rw [h₃ _ PartitionPathRenaming.topPath_adapted, move_zero]
theorem copy_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath CoordSlot) : (x.rescaleTime ξ).copyFiltration c = (x.copyFiltration c).rescaleTime ξ := by
  funext t; simp only [PartitionPath.copyFiltration, PartitionPath.rescaleTime, PartitionEntropy.div_nonpos_iff_of_pos hξ]
theorem copy_add_of_disjoint (c : ℕ) {I' : Finset CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    (x.add x').copyFiltration c = (x.copyFiltration c).add (x'.copyFiltration c) := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_realizing_copy c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.mono2 Finset.subset_union_left),
    h₃ _ (h'.mono2 Finset.subset_union_right), move_add]
end PartitionPath

structure DisjointCopySystem (m : ℕ) where
  I : Fin m → Finset CoordSlot
  hDisjoint7 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → finiteRenamingGroup CoordSlot
  I' : ∀ j, Fin (q j) → Finset CoordSlot
  exists_uniform_gram_eq : ∀ j k, ConfigPartition.move (g j k).1 (agreeOn (I j)) = agreeOn (I' j k)
  hMove4 : ∀ j k, ConfigPartition.move (g j k).1 (agreeOff (I j)) = agreeOff (I' j k)
  hDisjoint3 : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def DisjointCopySystem.pow {m : ℕ} (c : DisjointCopySystem m) (x : Fin m → PartitionPath CoordSlot) : PartitionPath CoordSlot :=
  PartitionPath.listSum2 (List.ofFn fun j =>
    (PartitionPath.listSum2 (List.ofFn fun k => (x j).move (c.g j k).1)).rescaleTime (1 / √(c.q j)))

namespace DisjointCopySystem
open PartitionPath
variable {m : ℕ} (c : DisjointCopySystem m) {x : Fin m → PartitionPath CoordSlot}
private theorem inv_sqrt_count_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem finite_support_pow_and_list_sum (h : ∀ j, (x j).AdaptedTo (c.I j)) : (c.pow x).IsFinitelyAdapted ∧ (PartitionPath.listSum2 (List.ofFn x)).IsFinitelyAdapted := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [DisjointCopySystem.pow, list_sum_of_fn_eq_sum]
    refine supported_sum_of_pairwise_disjoint _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [list_sum_of_fn_eq_sum]
      exact (supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => (h j).move (c.exists_uniform_gram_eq j k) (c.hMove4 j k))
        fun k _ k' _ hk => @c.hDisjoint3 ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).rescaleTime
          (c.inv_sqrt_count_pos j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.hDisjoint3 ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [list_sum_of_fn_eq_sum]; exact supported_sum_of_pairwise_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.hDisjoint7 hj
theorem pow_and_list_sum_scale {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → PartitionPath CoordSlot) :
    c.pow (fun j => (x j).rescaleTime ξ) = (c.pow x).rescaleTime ξ ∧
      PartitionPath.listSum2 (List.ofFn fun j => (x j).rescaleTime ξ) = (PartitionPath.listSum2 (List.ofFn x)).rescaleTime ξ := by
  refine ⟨?_, by rw [list_sum_of_fn_eq_sum, list_sum_of_fn_eq_sum, sum_scale _ _ hξ]⟩
  simp only [DisjointCopySystem.pow, list_sum_of_fn_eq_sum]
  rw [← sum_scale _ _ hξ]
  refine sum_congr2 fun j _ => ?_
  rw [scale_comm ξ, ← sum_scale _ _ hξ]; rfl
theorem pow_and_list_sum_zero : c.pow (fun _ => PartitionPath.zeroPath) = PartitionPath.zeroPath ∧
    PartitionPath.listSum2 (List.ofFn fun _ : Fin m => PartitionPath.zeroPath) = PartitionPath.zeroPath := by
  refine ⟨?_, by rw [list_sum_of_fn_eq_sum, sum_zero2]⟩
  simp only [DisjointCopySystem.pow, list_sum_of_fn_eq_sum, move_zero, sum_zero2]
  rw [sum_congr2 fun j _ => scale_zero2 (c.inv_sqrt_count_pos j), sum_zero2]
end DisjointCopySystem

structure SystemTransform where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace SystemTransform
open PartitionPath
variable (W : SystemTransform) {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
def weightedCopies (x : PartitionPath CoordSlot) : PartitionPath CoordSlot := PartitionPath.sum2 W.s fun c => (x.copyFiltration c).rescaleTime (W.w c)
def copySupport (I : Finset CoordSlot) : Finset CoordSlot := W.s.biUnion fun c => I.image (CoordSlot.copyIndex c)
private theorem pairwise_disjoint_copy_images (I : Finset CoordSlot) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CoordSlot.copyIndex c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (CoordSlot.copyIndex_inj e).1.symm
theorem supported_weighted_copies (h : x.AdaptedTo I) : (W.weightedCopies x).AdaptedTo (W.copySupport I) :=
  supported_sum_of_pairwise_disjoint _ _ _ (fun c hc => (h.copyFiltration c).rescaleTime (W.pos c hc)) (W.pairwise_disjoint_copy_images I)
theorem disjoint_copy_support (h : Disjoint I I') : Disjoint (W.copySupport I) (W.copySupport I') := by
  simp only [copySupport, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((CoordSlot.copyIndex_inj e).2 ▸ hn')
theorem weighted_copies_zero : W.weightedCopies PartitionPath.zeroPath = PartitionPath.zeroPath := by
  rw [weightedCopies, sum_congr2 fun c hc => by rw [map_preserves_basepoint, scale_zero2 (W.pos c hc)], sum_zero2]
theorem weighted_copies_scale {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath CoordSlot) : W.weightedCopies (x.rescaleTime ξ) = (W.weightedCopies x).rescaleTime ξ := by
  rw [weightedCopies, weightedCopies, ← sum_scale _ _ hξ]
  exact sum_congr2 fun c _ => by rw [copy_scale c hξ, scale_comm]
theorem weighted_copies_add_of_disjoint (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    W.weightedCopies (x.add x') = (W.weightedCopies x).add (W.weightedCopies x') := by
  rw [weightedCopies, weightedCopies, weightedCopies, ← sum_add2]
  exact sum_congr2 fun c hc => by rw [copy_add_of_disjoint c h h' hd, scale_add (W.pos c hc)]
theorem exists_move_weighted_copies {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I) :
    ∃ g', IsLocalRenaming g' ∧ ∀ x : PartitionPath CoordSlot, x.AdaptedTo I → W.weightedCopies (x.move g) = (W.weightedCopies x).move g' := by
  choose e h₁ h₂ h₃ using fun c => exists_renaming_realizing_copy c I
  obtain ⟨g', hg', he⟩ := exists_renaming_sum_move W.s _ (W.pairwise_disjoint_copy_images I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => PartitionEntropy.renaming_conj_of_move_agreement hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.agreeOn_move hg).1 (Renaming.agreeOn_move hg).2
  rw [weightedCopies, weightedCopies, ← he _ fun c hc => (hx.copyFiltration c).rescaleTime (W.pos c hc)]
  refine sum_congr2 fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, scale_transfer, ← PartitionPath.move_mul, ← PartitionPath.move_mul, inv_mul_cancel_right]
end SystemTransform

end AuxiliaryTheory
