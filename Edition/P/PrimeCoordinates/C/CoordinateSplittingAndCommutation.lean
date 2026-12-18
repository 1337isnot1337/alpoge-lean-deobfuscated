/- Reading edition
Defines integer-weight splitting F.split f Z via cellSplit, proves val preservation
and 4 * val (F.E B) stability for weights agreeing off B, and bounds dist2 between
commuted splits by twice the intersectionValSum increase on s covering f.
-/

module

public import P.PrimeCoordinates.P.ProjectionDecompositionsAndWeightFiltrations
public import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def coordinateSubmodule (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def splitByCoordinates (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.coordinateSubmodule f Z n
def IsFiberStable (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ toSubmodule2 Z, F.p {k | h k = m} w ∈ toSubmodule2 Z

variable {F}
theorem HasWeightFiltrations.step_eq {c : LocalModels.CellDecomposition M} (hc : F.HasWeightFiltrations c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem HasWeightFiltrations.opposite_step_neg_eq {c : LocalModels.CellDecomposition M} (hc : F.HasWeightFiltrations c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem HasWeightFiltrations.cellClosure {c : LocalModels.CellDecomposition M} (hc : F.HasWeightFiltrations c f) (Z : M.Sub Unit) : c.cellSplit Unit Z = F.splitByCoordinates f Z := by
  refine iSup_congr fun n => ?_
  rw [constPow_unit_eq, constPow_unit_eq, constPow_unit_eq, hc.step_eq, hc.opposite_step_neg_eq, ← Int.cast_one, ← Int.cast_add, hc.step_eq]
  rfl
theorem HasWeightFiltrations.eq {c c' : LocalModels.CellDecomposition M} (hc : F.HasWeightFiltrations c f) (hc' : F.HasWeightFiltrations c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨Filtration2.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), Filtration2.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem split_monotone (f : I → ℤ) : Monotone (F.splitByCoordinates f) := by
  obtain ⟨c, hc⟩ := F.exists_represented_grading f
  simpa only [← funext hc.cellClosure] using c.cellSplit_mono Unit
theorem val_split (f : I → ℤ) (Z : M.Sub Unit) : val (F.splitByCoordinates f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_represented_grading f
  exact hc.cellClosure Z ▸ c.dim_cellSplit Unit Z
theorem dist_split_le (f : I → ℤ) (Y Z : M.Sub Unit) : ValuedLattice.dist2 (F.splitByCoordinates f Y) (F.splitByCoordinates f Z) ≤ ValuedLattice.dist2 Y Z :=
  ValuedLattice.valDist_map_le (F.split_monotone f) (F.val_split f) Y Z

theorem gradedJetSpace_dist_le_four_dim {c c' : LocalModels.CellDecomposition M} (hc : F.HasWeightFiltrations c f) (hc' : F.HasWeightFiltrations c' g) (hB : ∀ k ∉ B, f k = g k) (X : SaturatedFamily M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : ValuedLattice.dist2 (X.gradedJetSpace γ c) (X.gradedJetSpace γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, IsSplitAlong (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.E_split_by_complement Bᶜ C
  refine SaturatedFamily.gradedJetSpace_dist_le_four_dim hγ X c c' (F.is_compl_E B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← E_inter]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem dist_split_le_of_eq_off (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ValuedLattice.dist2 (F.splitByCoordinates f Z) (F.splitByCoordinates g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_represented_grading f
  obtain ⟨c', hc'⟩ := F.exists_represented_grading g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [SaturatedFamily.gradedJetSpace_const one, hc.cellClosure, hc'.cellClosure] using F.gradedJetSpace_dist_le_four_dim hc hc' hB (SaturatedFamily.const Z) one

variable {F}
theorem mem_coordinate_submodule_iff {n : ℤ} {y : M.W} :
    y ∈ toSubmodule2 (F.coordinateSubmodule f Z n) ↔ ∃ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, hvMem, e⟩ := mem_sup_toSubmodule.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.mem_to_submodule_iff_proj_eq_self.1 hy'
    rw [← h₁, ← e, map_add, p_eq_zero_of_disjoint_support hvMem (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact p_eq_of_agree_on_support hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨mem_sup_toSubmodule.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (p_mem_E_of_inter_subset hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, p_mem_E_of_inter_subset hz' fun k _ h => le_of_eq h⟩
    have := F.p_inter_add_compl_apply Set.univ {k | f k = n} z
    rw [Set.univ_inter, p_univ_apply] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem proj_mem_split_of_mem_upper {n : ℤ} {z : M.W} (hz : z ∈ toSubmodule2 Z) (hz' : z ∈ toSubmodule2 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ toSubmodule2 (F.splitByCoordinates f Z) := toSubmodule_mono (le_iSup (F.coordinateSubmodule f Z) n) (mem_coordinate_submodule_iff.2 ⟨z, hz, hz', rfl⟩)
theorem split_eq_finset_sup {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.splitByCoordinates f Z = s.sup (F.coordinateSubmodule f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.coordinateSubmodule f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine le_of_toSubmodule_le fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := mem_coordinate_submodule_iff.1 hy
    rw [p_eq_zero_of_disjoint_support hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem split_submodule_le_of_proj_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : toSubmodule2 (F.splitByCoordinates f Z) ≤ T := by
  rw [split_eq_finset_sup (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine unit_submodule_finset_sup_le fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := mem_coordinate_submodule_iff.1 hy
  exact H n z hz hz'
theorem split_le_of_proj_mem {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ toSubmodule2 T) : F.splitByCoordinates f Z ≤ T :=
  le_of_toSubmodule_le fun _ hw => split_submodule_le_of_proj_mem H hw
theorem split_le_of_fiberwise_proj_mem {T : M.Sub Unit} (hStableZ : F.IsFiberStable h Z) (H : ∀ k₀, ∀ z ∈ toSubmodule2 Z,
    z ∈ toSubmodule2 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ toSubmodule2 T) : F.splitByCoordinates f Z ≤ T := by
  refine split_le_of_proj_mem fun n z hz hz' => ?_
  rw [← F.sum_p_inter_fibers_apply h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← p_apply_p]
    exact H k₀ _ (hStableZ _ z hz) (p_mem_E_of_inter_subset hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [p_eq_zero_of_disjoint_support hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem fiber_stable_split_neg (F : ProjectionDecomposition M I) (f : I → ℤ) (Z : M.Sub Unit) : F.IsFiberStable f (F.splitByCoordinates (-f) Z) := by
  intro m w hw
  refine split_submodule_le_of_proj_mem (T := (toSubmodule2 (F.splitByCoordinates (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [p_eq_self_of_support_subset (F.p_mem_E _ z) (B := {k | f k = m}) (by tiles)]
    exact proj_mem_split_of_mem_upper hz hz'
  · rw [p_eq_zero_of_disjoint_support (F.p_mem_E _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem split_E (F : ProjectionDecomposition M I) (f : I → ℤ) (A : Set I) : F.splitByCoordinates f (F.E A) = F.E A :=
  ValuedLattice.eq_of_le_of_val_le (split_le_of_proj_mem fun _ _ hz _ => p_mem_E_of_inter_subset hz fun _ hk _ => hk) (F.val_split f _).ge
theorem val_split_inf_upper (F : ProjectionDecomposition M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.splitByCoordinates f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_split f (Z ⊓ _)]
  congr 1
  refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_)
    (le_inf (F.split_monotone f inf_le_left) ((F.split_monotone f inf_le_right).trans (F.split_E f _).le))
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw.2]
  refine split_submodule_le_of_proj_mem (T := (toSubmodule2 (F.splitByCoordinates f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [p_eq_self_of_support_subset (F.p_mem_E _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact proj_mem_split_of_mem_upper ⟨hz, toSubmodule_mono (E_mono fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [p_eq_zero_of_disjoint_support (F.p_mem_E _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem split_eq_of_fiber_order_iff (hStableZ : F.IsFiberStable h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.splitByCoordinates f Z = F.splitByCoordinates g Z := by
  refine ValuedLattice.eq_of_le_of_val_le (split_le_of_fiberwise_proj_mem hStableZ fun k₀ z hz hz' => ?_) (by rw [val_split, val_split])
  rw [p_eq_of_agree_on_support hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact proj_mem_split_of_mem_upper hz (toSubmodule_mono (E_mono fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem split_split_eq_of_fiber_refinement (hY : F.IsFiberStable h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.splitByCoordinates g (F.splitByCoordinates f Y) = F.splitByCoordinates g Y := by
  refine (ValuedLattice.eq_of_le_of_val_le (split_le_of_fiberwise_proj_mem hY fun k₀ z hz hz' => ?_) (by rw [val_split, val_split, val_split])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ toSubmodule2 (F.splitByCoordinates f Y) :=
    proj_mem_split_of_mem_upper hz (toSubmodule_mono (E_mono fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := proj_mem_split_of_mem_upper (f := g) (n := g k₀) h₁ (p_mem_E_of_inter_subset hz' fun k hk _ => hk.1)
  rwa [p_apply_p, p_eq_of_agree_on_support hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem dist_split_split_le_of_refinement_off (hY : F.IsFiberStable h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ValuedLattice.dist2 (F.splitByCoordinates g (F.splitByCoordinates f Y)) (F.splitByCoordinates g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← split_split_eq_of_fiber_refinement hY ref]
  refine (F.dist_split_le g _ _).trans (F.dist_split_le_of_eq_off (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end ProjectionDecomposition

def intersectionValSum (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem intersection_val_sum_le_card_mul_mass (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : intersectionValSum x s Z ≤ s.card * M.mass2 := by
  rw [intersectionValSum]
  simpa using Finset.sum_le_card_nsmul s _ M.mass2 fun n _ => ValuedLattice.val_mono (le_top (a := Z ⊓ x n))
theorem intersection_val_sum_sub_le_card_dist (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    intersectionValSum x s Y - intersectionValSum x s Z ≤ s.card * ValuedLattice.dist2 Y Z := by
  rw [intersectionValSum, intersectionValSum, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (ValuedLattice.dist2 Y Z) fun n _ =>
    ((le_abs_self _).trans (ValuedLattice.abs_val_sub_le_valDist _ _)).trans (ValuedLattice.valDist_inf_le Y Z (x n))

namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem split_inf_E_le (A : Set I) : F.splitByCoordinates g (Z ⊓ F.E A) ≤ F.splitByCoordinates g Z ⊓ F.E A :=
  le_inf (F.split_monotone g inf_le_left) ((F.split_monotone g inf_le_right).trans (F.split_E g A).le)
theorem intersection_val_sum_le_split (A : ℤ → Set I) : intersectionValSum (fun n => F.E (A n)) s Z ≤ intersectionValSum (fun n => F.E (A n)) s (F.splitByCoordinates g Z) :=
  Finset.sum_le_sum fun n _ => (F.val_split g _).ge.trans (ValuedLattice.val_mono (F.split_inf_E_le g Z (A n)))
theorem intersection_val_sum_split_eq : intersectionValSum (fun n => F.E {k | n ≤ f k}) s (F.splitByCoordinates f Z) = intersectionValSum (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.val_split_inf_upper f Z n
theorem projected_split_le_split_coordinate (n : ℤ) : (F.splitByCoordinates g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.splitByCoordinates g (F.coordinateSubmodule f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.is_compl_E {k | n < f k}
  have hU : F.splitByCoordinates g (S ⊓ Q) ≤ Q := (F.split_inf_E_le g S _).trans inf_le_right
  have hPLeSplit : P ≤ F.splitByCoordinates g S := (F.split_E g _).ge.trans (F.split_monotone g le_sup_right)
  have hValSup : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := ValuedLattice.val_sup_add_val_inf2 U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, CompleteValuedLattice.val_bot, add_zero] at this
  have e : F.splitByCoordinates g (S ⊓ Q) ⊔ P = F.splitByCoordinates g S := by
    refine ValuedLattice.eq_of_le_of_val_le (sup_le (F.split_monotone g inf_le_left) hPLeSplit) (le_of_eq ?_)
    rw [hValSup _ hU, val_split, val_split, ← hValSup _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.splitByCoordinates g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.split_monotone g le_sup_left) hPLeSplit)
    _ = F.splitByCoordinates g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem dist_commuted_splits_le (hs : ∀ k, f k ∈ s) : ValuedLattice.dist2 (F.splitByCoordinates f (F.splitByCoordinates g Z)) (F.splitByCoordinates g (F.splitByCoordinates f Z)) ≤
    2 * (intersectionValSum (fun n => F.E {k | n ≤ f k}) s (F.splitByCoordinates g Z) - intersectionValSum (fun n => F.E {k | n ≤ f k}) s Z) := by
  have hValEq : val (F.splitByCoordinates f (F.splitByCoordinates g Z)) = val (F.splitByCoordinates g (F.splitByCoordinates f Z)) := by simp only [val_split]
  have h₁ := ValuedLattice.val_sub_eq_rel_sub (F.splitByCoordinates f (F.splitByCoordinates g Z)) (F.splitByCoordinates g (F.splitByCoordinates f Z))
  rw [ValuedLattice.valDist_eq_rel_add_rel, show ValuedLattice.rel (F.splitByCoordinates g (F.splitByCoordinates f Z)) _ = ValuedLattice.rel _ (F.splitByCoordinates g (F.splitByCoordinates f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [split_eq_finset_sup (f := f) (Z := F.splitByCoordinates g Z) hs, intersectionValSum, intersectionValSum, ← Finset.sum_sub_distrib]
  refine (ValuedLattice.rel_finset_sup_le _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (ValuedLattice.rel_anti_right _ ((F.projected_split_le_split_coordinate f g Z n).trans (F.split_monotone g (le_iSup (F.coordinateSubmodule f Z) n)))).trans ?_
  refine ((ValuedLattice.rel_inf_le _ _ _).trans (ValuedLattice.rel_sup_le _ _ _)).trans (le_of_eq ?_)
  rw [ValuedLattice.rel, inf_eq_right.2 (F.split_inf_E_le g Z _), val_split]
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
