/- Reading edition
Bounds the lattice distance between graded jet spaces of two cell decompositions by four
times the dimension of a complement, when all steps split along complementary subspaces
and agree on one factor.
-/

module
public import P.Auxiliary.G.GradedJetSpaceCellDecomposition
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def PreservesIndexedData (p : M.W →ₗ[K] M.W) (c c' : CellDecomposition M) : Prop :=
  (∀ m, ∀ w ∈ (intStep c.z m).toSubmodule2, p w ∈ (intStep c'.z m).toSubmodule2) ∧ ∀ m, ∀ w ∈ (intStep c.z' m).toSubmodule2, p w ∈ (intStep c'.z' m).toSubmodule2

theorem PreservesIndexedData.swap {p : M.W →ₗ[K] M.W} {c c' : CellDecomposition M} (h : PreservesIndexedData p c c') : PreservesIndexedData p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem dim_sub_inf_le_of_le_sup {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    FiniteRankModel.size2 U - FiniteRankModel.size2 (U ⊓ X) ≤ FiniteRankModel.size2 Y - FiniteRankModel.size2 (X ⊓ Y) := by
  have := FiniteRankModel.dim_sup_add_dim_inf U X; have := FiniteRankModel.dim_sup_add_dim_inf X Y
  have := FiniteRankModel.dim_strictMono.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem dim_inf_sub_le_of_le {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    FiniteRankModel.size2 (J ⊓ X) - FiniteRankModel.size2 (J ⊓ Y) ≤ FiniteRankModel.size2 X - FiniteRankModel.size2 Y := by
  have := dim_sub_inf_le_of_le_sup (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.toSubmodule2 ↔ p w = 0) (combined_hypotheses : ∀ w, w - p w ∈ B.toSubmodule2)
  {c c' : CellDecomposition M} (h : PreservesIndexedData p c c') (h' : PreservesIndexedData p c' c')

include h in
private theorem base_change_point_map_comm (m : ℤ) (w : M.W) : p (prob c m w) = prob c' m (p w) := by
  have hc : ∀ l, prob c' l (p (prob c l w)) = p (prob c l w) := fun l =>
    projection_eq_self_of_mem_both (h.1 l _ (projection_mem_intStep c l w)) (h.2 (-l) _ (projection_mem_opposite_intStep c l w))
  conv_rhs => rw [← sum_projections_eq_self c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, projection_orthogonal c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [projection_zero_below_bound, projection_zero_above_bound, hm]

include ker combined_hypotheses h h' in
private theorem graded_subobject_le_of_contains {V : M.Sub Unit} (hV : B ≤ V) : c.cellClosure Unit V ≤ c'.cellClosure Unit V := by
  have hB : B ≤ c'.cellClosure Unit V := le_of_toSubmodule_le fun b hb => by
    rw [← sum_projections_eq_self c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hImageMemB : prob c' m b ∈ B.toSubmodule2 := (ker _).2 (by rw [base_change_point_map_comm h', (ker b).1 hb, map_zero])
    simpa only [projection_idempotent] using projection_mem_gradedSubobject (toSubmodule_mono hV hImageMemB) (projection_mem_intStep c' m b)
  have hpPreservesV : ∀ a ∈ V.toSubmodule2, p a ∈ V.toSubmodule2 := fun a ha => by simpa using sub_mem ha (toSubmodule_mono hV (combined_hypotheses a))
  rw [gradedSubobject_eq_iSup c V]
  refine iSup_le fun m => le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨hw1, hwMem⟩ := mem_inf_toSubmodule.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_toSubmodule.1 hw1
  obtain ⟨haMem, ham⟩ := mem_inf_toSubmodule.1 ha
  have hAddMemLevel : a + b ∈ (intStep c.z m).toSubmodule2 := add_mem ham (toSubmodule_mono (intStep_antitone c.z (by omega)) hb)
  have e : a + b = prob c m a := by
    rw [← projection_eq_self_of_mem_both hAddMemLevel hwMem, map_add, (mem_intStep_iff_projections_below.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (prob c m a) (p (prob c m a))]
  refine add_mem (toSubmodule_mono hB (combined_hypotheses _)) ?_
  rw [base_change_point_map_comm h]
  exact projection_mem_gradedSubobject (hpPreservesV a haMem) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_sup_complement {E : M.Sub (Fin n)} (hE : E ≤ joinShiftedUnit (intStep c.z) n N) (hRenamed : E ≤ joinShiftedUnit (intStep c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_toSubmodule_le fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hE).1 hw
  refine mem_sup_toSubmodule_iff_sub.2 ⟨sumGradedProjections c' n N x, (mem_lead_iff hRenamed).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumGradedProjections, sumGradedProjections, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, base_change_point_map_comm h, base_change_point_map_comm h', sub_self])

include combined_hypotheses h in
private theorem step_intersection_dim_drop_le (m : ℤ) :
    FiniteRankModel.size2 (M := M) (intStep c.z (m + 1) ⊓ intStep c'.z m) - FiniteRankModel.size2 (M := M) (intStep c.z (m + 1) ⊓ intStep c'.z (m + 1)) ≤
      FiniteRankModel.size2 (M := M) (intStep c'.z m ⊓ B) - FiniteRankModel.size2 (M := M) (intStep c'.z (m + 1) ⊓ B) := by
  have hs : intStep c'.z (m + 1) ≤ intStep c'.z m := intStep_antitone c'.z (by omega)
  have := dim_sub_inf_le_of_le_sup (U := intStep c.z (m + 1) ⊓ intStep c'.z m) (X := intStep c'.z (m + 1)) (Y := intStep c'.z m ⊓ B)
    (le_of_toSubmodule_le fun w hw => mem_sup_toSubmodule_iff_sub.2 ⟨p w, h.1 (m + 1) w (mem_inf_toSubmodule.1 hw).1,
      mem_inf_toSubmodule.2 ⟨sub_mem (mem_inf_toSubmodule.1 hw).2
        (toSubmodule_mono hs (h.1 (m + 1) w (mem_inf_toSubmodule.1 hw).1)), combined_hypotheses w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include combined_hypotheses h in
private theorem window_intersection_dim_drop_le : FiniteRankModel.size2 (M := M) (joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c'.z m) n N ⊓ joinShiftedUnit (intStep c.z) n (N + 1)) -
    FiniteRankModel.size2 (joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c'.z m) n (N + 1)) ≤ FiniteRankModel.size2 B := by
  let f : ℕ → ℝ := fun i => FiniteRankModel.size2 (M := M) (intStep c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, FiniteRankModel.size2 (M := M) (intStep c.z (N - i) ⊓ intStep c'.z (N - i) ⊓ intStep c.z (N + 1 - i)) -
      FiniteRankModel.size2 (M := M) (intStep c.z (N + 1 - i) ⊓ intStep c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (intStep c'.z _),
      inf_eq_right.2 (intStep_antitone c.z (by omega : N - i ≤ N - i + 1))]
    linarith [step_intersection_dim_drop_le combined_hypotheses h (N - i)]
  simp only [joinShiftedUnit, sigmaTensor_inf, rank_sigmaTensor, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ FiniteRankModel.size2 B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (FiniteRankModel.dim_strictMono.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)

include hg combined_hypotheses h in
private theorem growth_sub_common_lead_dim_le (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.growthRate - FiniteRankModel.size2 (lead c (n + 1) N (filteredWindow 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) g (n + 1) N)) ≤ FiniteRankModel.size2 B := by
  have hΓ : Antitone fun m => intStep c.z m ⊓ intStep c'.z m := fun a b hab =>
    inf_le_inf (intStep_antitone _ hab) (intStep_antitone _ hab)
  have hS : filteredWindow 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) g (n + 1) N ≤ joinShiftedUnit (intStep c.z) (n + 1) N :=
    (filtered_window_le_window 𝔟 _).trans (coefficient_window_mono fun _ => inf_le_left)
  have e := dim_filtered_window_difference 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) hg (n := n) (N := N)
    (by simp only [intStep_eq_bot_of_lt c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [intStep_eq_top_of_le_neg c.int h₁, intStep_eq_top_of_le_neg c'.int h₁', inf_top_eq])
  have := dim_inf_sub_le_of_le (𝔟.jets g (n + 1))
    (le_inf (coefficient_window_succ_le hΓ (n + 1) N) (coefficient_window_mono (s' := intStep c.z) fun _ => inf_le_left))
  have := window_intersection_dim_drop_le combined_hypotheses h (n := n + 1) (N := N)
  rw [dimension_lead hS]
  simp only [filteredWindow, inf_assoc] at e this ⊢
  linarith

include hg ker combined_hypotheses h h' in
private theorem graded_jet_rel_le_twice_dim : ValuedLattice.rel (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤ 2 * FiniteRankModel.size2 B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := growth_sub_common_lead_dim_le combined_hypotheses h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← dimension_stable_lead 𝔟 hg c] at hlg
  set E := filteredWindow 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) g (2 * R + 1) R
  have hE : E ≤ joinShiftedUnit (intStep c.z) (2 * R + 1) R :=
    (filtered_window_le_window 𝔟 _).trans (coefficient_window_mono fun _ => inf_le_left)
  have hRenamed : E ≤ joinShiftedUnit (intStep c'.z) (2 * R + 1) R :=
    (filtered_window_le_window 𝔟 _).trans (coefficient_window_mono fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ gradedMatrixAction 𝔟 g c := by
    rw [← lead_eq_stable_lead (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_mono (inf_le_inf_left _ (coefficient_window_mono fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ gradedMatrixAction 𝔟 g c' := by
    rw [← lead_eq_stable_lead (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_mono (inf_le_inf_left _ (coefficient_window_mono fun _ => inf_le_right))
  replace hG' := (lead_le_sup_complement ker h h' hE hRenamed).trans (sup_le_sup_right hG' B)
  rw [gradedJetSpace_eq_graded_jetLead, gradedJetSpace_eq_graded_jetLead]
  have hY := ((swap c).cellClosure_mono Unit hG').trans
    (graded_subobject_le_of_contains ker combined_hypotheses h.swap h'.swap le_sup_right)
  have h1 := dim_inf_sub_le_of_le ((swap c).cellClosure Unit (gradedMatrixAction 𝔟 g c)) ((swap c').cellClosure_mono Unit
    (le_sup_left : gradedMatrixAction 𝔟 g c' ≤ gradedMatrixAction 𝔟 g c' ⊔ B))
  have h2 := FiniteRankModel.dim_strictMono.monotone (le_inf ((swap c).cellClosure_mono Unit hG) hY)
  have h3 := FiniteRankModel.dim_sup_add_dim_inf (gradedMatrixAction 𝔟 g c') B
  have h4 : 0 ≤ FiniteRankModel.size2 (gradedMatrixAction 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [CellDecomposition.dim_cellClosure] at h1 h2
  rw [ValuedLattice.rel, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, CellDecomposition.dim_cellClosure]
  linarith

end Projection

theorem gradedJetSpace_dist_le_four_dim {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c c' : CellDecomposition M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValuedLattice.dist2 (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤ 4 * FiniteRankModel.size2 B := by
  obtain ⟨p, hpFixesA, ker, combined_hypotheses⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.toSubmodule2, p a = a) ∧
      (∀ w, w ∈ B.toSubmodule2 ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.toSubmodule2 := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => mem_iff_apply_mem_to_submodule.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.toSubmodule2, p w ∈ S'.toSubmodule2 := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_toSubmodule.1 hw
    rw [map_add, (ker b).1 (mem_inf_toSubmodule.1 hb).2, add_zero, hpFixesA a (mem_inf_toSubmodule.1 ha).2]
    exact toSubmodule_mono hS' ha
  have h1 := graded_jet_rel_le_twice_dim ker combined_hypotheses
    ⟨fun m => key m _ (by simp [intStep]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [intStep]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [intStep]) _ inf_le_left,
      fun m => key m _ (by simp [intStep]) _ inf_le_left⟩ hg 𝔟
  have h2 := graded_jet_rel_le_twice_dim ker combined_hypotheses
    ⟨fun m => key m _ (by simp [intStep]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [intStep]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [intStep]) _ inf_le_left,
      fun m => key m _ (by simp [intStep]) _ inf_le_left⟩ hg 𝔟
  have hm := FiniteRankModel.dim_sup_add_dim_inf (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c')
  rw [ValuedLattice.rel, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim] at h1 h2
  rw [inf_comm] at h2
  rw [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  linarith

end LocalModels.GradedJet
end AuxiliaryTheory
