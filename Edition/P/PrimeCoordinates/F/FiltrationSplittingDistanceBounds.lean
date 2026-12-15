/- Reading edition
Defines splitting by integer weights and bounds the distance between successive splittings
in opposite orders using changes in sums of intersection valuations.
-/

module

public import P.PrimeCoordinates.P.ProjectionDecompositionAndGrading
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]
namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def coordinateSubmodule (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def inducedMap (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.coordinateSubmodule f Z n
def IsFiberStable (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ toSubmodule2 Z, F.p {k | h k = m} w ∈ toSubmodule2 Z
variable {F}
theorem DegreeCompatible.exists_power_series_correction {c : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]; congr 1; ext; simp
theorem DegreeCompatible.opposite_step_neg_eq {c : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem DegreeCompatible.cellClosure {c : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c f) (Z : M.Sub Unit) :
    c.cellClosure Unit Z = F.inducedMap f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [constPow_unit_eq, coordinateSubmodule, e, hc.exists_power_series_correction, hc.opposite_step_neg_eq]
theorem DegreeCompatible.eq {c c' : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c f) (hc' : F.DegreeCompatible c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨Filtration2.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    Filtration2.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem split_monotone (f : I → ℤ) : Monotone (F.inducedMap f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem val_split (f : I → ℤ) (Z : M.Sub Unit) : val (F.inducedMap f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_represented_grading f
  rw [← hc.cellClosure]; exact c.dim_cellClosure Unit Z
theorem dist_graphSubgroup_le (f : I → ℤ) (Y Z : M.Sub Unit) : ValuedLattice.dist2 (F.inducedMap f Y) (F.inducedMap f Z) ≤ ValuedLattice.dist2 Y Z :=
  ValuedLattice.valDist_map_le (F.split_monotone f) (F.val_split f) Y Z
theorem gradedJetSpace_dist_le_four_dim {c c' : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c f) (hc' : F.DegreeCompatible c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    ValuedLattice.dist2 (X.gradedJetSpace γ c) (X.gradedJetSpace γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← E_inter, ← E_inter]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := SaturatedFamily.gradedJetSpace_dist_le_four_dim hγ X c c' (F.is_compl_E Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, E_split_by_complement, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem dist_split_le_of_eq_off (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ValuedLattice.dist2 (F.inducedMap f Z) (F.inducedMap g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_represented_grading f; obtain ⟨c', hc'⟩ := F.exists_represented_grading g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.gradedJetSpace_dist_le_four_dim hc hc' hB (SaturatedFamily.const Z) h1
  rwa [SaturatedFamily.gradedJetSpace_const h1, SaturatedFamily.gradedJetSpace_const h1, hc.cellClosure, hc'.cellClosure] at this
variable {F}
theorem mem_coordinate_submodule_iff {n : ℤ} {y : M.W} :
    y ∈ toSubmodule2 (F.coordinateSubmodule f Z n) ↔ ∃ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, hWitness, rfl⟩ := mem_sup_toSubmodule.1 (mem_inf_toSubmodule.1 hy).1
    refine ⟨u, (mem_inf_toSubmodule.1 hu).1, (mem_inf_toSubmodule.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← p_eq_zero_of_disjoint_support hWitness (B := {k | f k = n}) (by tiles), ← map_add,
      p_eq_of_agree_on_support (mem_inf_toSubmodule.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.mem_to_submodule_iff_proj_eq_self.1 (mem_inf_toSubmodule.1 hu).2,
      F.mem_to_submodule_iff_proj_eq_self.1 (toSubmodule_mono (E_mono (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) hWitness)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine mem_inf_toSubmodule.2 ⟨mem_sup_toSubmodule.2 ⟨z, mem_inf_toSubmodule.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (p_mem_E_of_inter_subset hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      p_mem_E_of_inter_subset hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.mem_to_submodule_iff_proj_eq_self.1 hz']
    rw [← F.p_inter_add_compl_apply _ {k | f k = n}, add_neg_cancel_right,
      p_eq_of_agree_on_support hz' (B' := {k | f k = n}) (by tiles)]
theorem mem_split_iff {n : ℤ} {z : M.W} (hz : z ∈ toSubmodule2 Z) (hz' : z ∈ toSubmodule2 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ toSubmodule2 (F.inducedMap f Z) :=
  toSubmodule_mono (le_iSup (F.coordinateSubmodule f Z) n) (mem_coordinate_submodule_iff.2 ⟨z, hz, hz', rfl⟩)
theorem split_eq_finset_sup {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.inducedMap f Z = s.sup (F.coordinateSubmodule f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.coordinateSubmodule f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine le_of_toSubmodule_le fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := mem_coordinate_submodule_iff.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), p_empty_apply]; exact zero_mem _
theorem split_submodule_le_of_proj_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    toSubmodule2 (F.inducedMap f Z) ≤ T := by
  rw [split_eq_finset_sup (s := Finset.univ.image f) (by simp)]
  exact unit_submodule_finset_sup_le fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := mem_coordinate_submodule_iff.1 hy; exact H n z hz hz'
theorem split_le_of_proj_mem {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ toSubmodule2 Z, z ∈ toSubmodule2 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ toSubmodule2 T) : F.inducedMap f Z ≤ T :=
  le_of_toSubmodule_le fun _ hw => split_submodule_le_of_proj_mem H hw
theorem split_le_of_fiberwise_proj_mem {T : M.Sub Unit} (hDataZ : F.IsFiberStable h Z) (H : ∀ k₀, ∀ z ∈ toSubmodule2 Z,
    z ∈ toSubmodule2 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ toSubmodule2 T) : F.inducedMap f Z ≤ T := by
  refine split_le_of_proj_mem fun n z hz hz' => ?_
  rw [← F.sum_p_inter_fibers_apply h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.p_apply_p]
    exact H k₀ _ (hDataZ _ z hz) (p_mem_E_of_inter_subset hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      p_empty_apply]; exact zero_mem _
theorem fiber_stable_split_neg (F : ProjectionDecomposition M I) (f : I → ℤ) (Z : M.Sub Unit) : F.IsFiberStable f (F.inducedMap (-f) Z) :=
    fun m _ hw =>
  split_submodule_le_of_proj_mem (T := (toSubmodule2 (F.inducedMap (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.p_apply_p]
    by_cases e : m = -n
    · rw [p_eq_of_agree_on_support hz' (B' := {k | (-f) k = n}) (by tiles)]; exact mem_split_iff hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), p_empty_apply]
      exact zero_mem _) hw
theorem split_E (F : ProjectionDecomposition M I) (f : I → ℤ) (A : Set I) : F.inducedMap f (F.E A) = F.E A :=
  ValuedLattice.eq_of_le_of_val_le (split_le_of_proj_mem fun _ _ hz _ => p_mem_E_of_inter_subset hz fun _ hk _ => hk) (F.val_split f _).ge
theorem val_split_inf_upper (F : ProjectionDecomposition M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.inducedMap f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_split f (Z ⊓ _)]
  refine congrArg val (le_antisymm (le_of_toSubmodule_le fun w hw => ?_)
    (le_inf (F.split_monotone f inf_le_left) ((F.split_monotone f inf_le_right).trans (F.split_E f _).le)))
  have := split_submodule_le_of_proj_mem (T := (toSubmodule2 (F.inducedMap f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (mem_inf_toSubmodule.1 hw).1
  · rwa [Submodule.mem_comap, F.mem_to_submodule_iff_proj_eq_self.1 (mem_inf_toSubmodule.1 hw).2] at this
  rw [Submodule.mem_comap, F.p_apply_p]
  by_cases hl : n ≤ l
  · rw [p_eq_of_agree_on_support hz' (B' := {k | f k = l}) (by tiles)]
    exact mem_split_iff (mem_inf_toSubmodule.2 ⟨hz, toSubmodule_mono (E_mono fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [p_eq_zero_of_disjoint_support hz' (by tiles)]; exact zero_mem _
theorem split_eq_of_fiber_order_iff (hDataZ : F.IsFiberStable h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.inducedMap f Z = F.inducedMap g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.inducedMap f Z ≤ F.inducedMap g Z :=
    fun {f g} H => split_le_of_fiberwise_proj_mem hDataZ fun k₀ z hz hz' => by
      rw [p_eq_of_agree_on_support hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact mem_split_iff hz (toSubmodule_mono (E_mono fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem split_split_eq_of_fiber_refinement (hY : F.IsFiberStable h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.inducedMap g (F.inducedMap f Y) = F.inducedMap g Y := by
  refine (ValuedLattice.eq_of_le_of_val_le (split_le_of_fiberwise_proj_mem hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [val_split, val_split, val_split]))).symm
  have hw := mem_split_iff (f := f) hz
    (toSubmodule_mono (E_mono fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := mem_split_iff (f := g) hw (p_mem_E_of_inter_subset hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.p_apply_p, p_eq_of_agree_on_support hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem dist_split_split_le_of_refinement_off (hY : F.IsFiberStable h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ValuedLattice.dist2 (F.inducedMap g (F.inducedMap f Y)) (F.inducedMap g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have hEqOff : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← split_split_eq_of_fiber_refinement (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.dist_graphSubgroup_le g _ _).trans (F.dist_split_le_of_eq_off hEqOff Y)
end ProjectionDecomposition
def intersectionValSum (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem intersection_val_sum_le_card_mul_mass (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    intersectionValSum x s Z ≤ s.card * M.mass2 :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => CompleteValuedLattice.val_le_total (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem intersection_val_sum_sub_le_card_dist (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    intersectionValSum x s Y - intersectionValSum x s Z ≤ s.card * ValuedLattice.dist2 Y Z := by
  rw [intersectionValSum, intersectionValSum, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((ValuedLattice.abs_val_sub_le_valDist _ _).trans (ValuedLattice.valDist_inf_le Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem split_inf_E_le (A : Set I) : F.inducedMap g (Z ⊓ F.E A) ≤ F.inducedMap g Z ⊓ F.E A :=
  le_inf (F.split_monotone g inf_le_left) ((F.split_monotone g inf_le_right).trans (F.split_E g A).le)
theorem intersection_val_sum_le_split (A : ℤ → Set I) :
    intersectionValSum (fun n => F.E (A n)) s Z ≤ intersectionValSum (fun n => F.E (A n)) s (F.inducedMap g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.val_split g _).symm.le.trans (ValuedLattice.val_mono (F.split_inf_E_le g Z (A n)))
theorem intersection_val_sum_split_eq :
    intersectionValSum (fun n => F.E {k | n ≤ f k}) s (F.inducedMap f Z) = intersectionValSum (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.val_split_inf_upper f Z n
theorem projected_split_le_split_coordinate (n : ℤ) :
    (F.inducedMap g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.inducedMap g (F.coordinateSubmodule f Z n) := by
  refine le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨u, hu, v, hWitness, rfl⟩ := mem_sup_toSubmodule.1 (mem_inf_toSubmodule.1 hw).1
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 (mem_inf_toSubmodule.1 hw).2, map_add, p_eq_zero_of_disjoint_support hWitness (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (split_submodule_le_of_proj_mem (T := (toSubmodule2 (F.inducedMap g (F.coordinateSubmodule f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.p_apply_p, Set.inter_comm, ← F.p_apply_p]
  exact mem_split_iff (mem_coordinate_submodule_iff.2 ⟨z, (mem_inf_toSubmodule.1 hz).1, (mem_inf_toSubmodule.1 hz).2,
    (p_eq_of_agree_on_support (mem_inf_toSubmodule.1 hz).2 (by tiles)).symm⟩) (p_mem_E_of_inter_subset hz' fun _ hk _ => hk)
theorem dist_commuted_splits_le (hs : ∀ k, f k ∈ s) : ValuedLattice.dist2 (F.inducedMap f (F.inducedMap g Z)) (F.inducedMap g (F.inducedMap f Z)) ≤
    2 * (intersectionValSum (fun n => F.E {k | n ≤ f k}) s (F.inducedMap g Z) -
      intersectionValSum (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, ValuedLattice.rel (t.sup (F.coordinateSubmodule f (F.inducedMap g Z))) (F.inducedMap g (F.inducedMap f Z)) ≤
      ∑ n ∈ t, (val (F.inducedMap g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (ValuedLattice.rel_eq_zero_of_le bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (ValuedLattice.rel_sup_left_le2 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.projected_split_le_split_coordinate f g Z n).trans (F.split_monotone g (le_iSup (F.coordinateSubmodule f Z) n))
    refine (ValuedLattice.rel_anti_right _ hX).trans ((ValuedLattice.rel_inf_le _ _ _).trans
      ((ValuedLattice.rel_sup_le _ _ _).trans_eq ?_))
    rw [ValuedLattice.rel, inf_eq_right.2 (F.split_inf_E_le g Z _), F.val_split]
  have h1 := sub s
  rw [← split_eq_finset_sup (F := F) (Z := F.inducedMap g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := ValuedLattice.val_sub_eq_rel_sub (F.inducedMap f (F.inducedMap g Z)) (F.inducedMap g (F.inducedMap f Z))
  simp only [val_split, sub_self] at h2
  simp only [intersectionValSum, ValuedLattice.valDist_eq_rel_add_rel]
  linarith
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
