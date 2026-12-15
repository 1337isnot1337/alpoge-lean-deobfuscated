/- Reading edition
Studies graded filtrations along descending flags, showing they preserve Gram pairings, do
not increase translated distances, and that finite-step filtrations become coordinate
filtrations or are approximated arbitrarily closely.
-/

module

public import P.Auxiliary.A.AdmissibleReparametrizationsOfFiltrations
public import P.Auxiliary.F.FlagCoordinateSubmodulesAndGradedLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R}
open MetricCone

private theorem comparable_of_eq_top_or_bot_or_eq {L : Type*} [CompleteValuedLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace DescendingFlag
variable (C : M.DescendingFlag) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem gram_gradedFiltration (x : M.F) : pairing2 (C.gradedFiltration x) (C.gradedFiltration V) = pairing2 x V := by
  refine C.inner_graded_of_comparable x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem iInf_dist_add_smul_le_graded_of_bound {x : M.F} {A : ℝ≥0} (hx : Filtration2.SupportedIn x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.gradedFiltration x) (C.gradedFiltration y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := Filtration2.comp _ (Filtration2.admissible_stepSum s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    comparable_of_eq_top_or_bot_or_eq (hg j) (Filtration2.step_comparable_box_stepSum s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    comparable_of_eq_top_or_bot_or_eq (hg j) (Filtration2.step_comparable _ V (g j) a)
  have hGradedFiltrationAdd (z : M.F) : C.gradedFiltration (z ⊞₂ W) = C.gradedFiltration z ⊞₂ C.gradedFiltration W := by
    simpa [induced_eq_graded_filtration] using
      C.pushforward2.transfer_add_of_inner_eq (x := z) (y := W) (by simpa [induced_eq_graded_filtration] using C.inner_graded_of_comparable z hW)
  have hn (z : M.F) : norm2 (C.gradedFiltration z) = norm2 z := by simpa [induced_eq_graded_filtration] using C.pushforward2.normOf_transfer z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.gradedFiltration (x ⊞₂ W)) (C.gradedFiltration (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, hn, hn, inner_comm (C.gradedFiltration _),
      C.inner_graded_of_comparable _ hxW, inner_comm]
  refine (Filtration2.iInf_dist_le_dist_comp_stepSum s (2 * A) V x y).trans ?_
  rw [hdist, hGradedFiltrationAdd, hGradedFiltrationAdd]
  simpa using dist_box_eq_of_compatible (C.gradedFiltration x) (C.gradedFiltration W) (C.gradedFiltration y) (C.gradedFiltration W)

theorem iInf_dist_add_smul_le_dist_graded (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.gradedFiltration x) (C.gradedFiltration y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := Filtration2.exists_finite_step_approx2 x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := dist_box_eq_of_compatible x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.iInf_dist_add_smul_le_graded_of_bound hC hz y, dist_triangle (C.gradedFiltration z) (C.gradedFiltration x) (C.gradedFiltration y),
    dist_comm x z, (by simpa [induced_eq_graded_filtration] using C.pushforward2.lipschitz_one_transfer.dist_le_mul z x :
      dist (C.gradedFiltration z) (C.gradedFiltration x) ≤ dist z x)]
end DescendingFlag

theorem exists_flag_gradedFiltration_eq_coord {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.DescendingFlag) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.gradedFiltration W = C.flagCombination v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := Filtration2.exists_finite_step_representation hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have constantLift_le_coordRing : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have depth_bounds_of_le_c : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.DescendingFlag :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ constantLift_le_coordRing 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.graded_eq_coordinate_filtration (fun j => depth_bounds_of_le_c _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (depth_bounds_of_le_c _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => constantLift_le_coordRing k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => constantLift_le_coordRing _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem exists_flag_dist_gradedFiltration_lt (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.DescendingFlag) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.gradedFiltration V) (C.flagCombination v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := Filtration2.exists_finite_step_approx V hε
  obtain ⟨C, v, hC, hgr⟩ := exists_flag_gradedFiltration_eq_coord hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [DescendingFlag.induced_eq_graded_filtration] using (C.pushforward2.lipschitz_one_transfer.dist_le_mul V W).trans_lt (by simpa using hVW)
end FiniteRankModel

end AuxiliaryTheory
