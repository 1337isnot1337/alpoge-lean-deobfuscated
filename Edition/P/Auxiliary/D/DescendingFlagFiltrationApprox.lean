/- Reading edition
For a descending flag C of ⊤, ⊥, and V-steps, proves pairing2 invariance with V and
bounds ⨅ t, dist (x ⊞₂ t • V) (y ⊞₂ t • V) by graded distance. Represents finite-step
gradings and ε-approximates C.gradedFiltration V by coordinate filtrations.
-/

module

public import P.Auxiliary.R.ReparametrizationByStepFunctions
public import P.Auxiliary.C.ChainGradedCoordinateFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R}
open MetricCone

private theorem bddBelow_dist_add_smul (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem comparable_of_eq_top_or_bot_or_eq {L : Type*} [CompleteValuedLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace DescendingFlag
variable (C : M.DescendingFlag) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem gram_gradedFiltration (x : M.F) : pairing2 (C.gradedFiltration x) (C.gradedFiltration V) = pairing2 x V :=
  C.inner_graded_of_comparable x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem iInf_dist_add_smul_le_graded_of_bound {x : M.F} {A : ℝ≥0} (hx : Filtration2.SupportedIn x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.gradedFiltration x) (C.gradedFiltration y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (Filtration2.iInf_dist_le_dist_comp_stepSum (Finset.univ.image g) (2 * A) V x y).trans ?_
  have hZComparable := fun j a => comparable_of_eq_top_or_bot_or_eq (hg j)
    (Filtration2.step_comparable (Filtration2.admissible_stepSum (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => comparable_of_eq_top_or_bot_or_eq (hg j)
    (Filtration2.step_comparable_box_stepSum _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize Filtration2.comp _ (Filtration2.admissible_stepSum (Finset.univ.image g) (2 * A)) V = Z at hZComparable hX ⊢
  have iso : dist (C.gradedFiltration (y ⊞₂ Z)) (C.gradedFiltration (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    Filtration2.dist_map_eq_of_inner_eq _ _ _ (C.inner_graded_of_comparable _ hX)
  have box : ∀ z, C.gradedFiltration (z ⊞₂ Z) = C.gradedFiltration z ⊞₂ C.gradedFiltration Z := fun z =>
    C.pushforward2.transfer_add_of_inner_eq (C.inner_graded_of_comparable z hZComparable)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_box_le_add_dist _ (C.gradedFiltration Z) _ (C.gradedFiltration Z)

theorem iInf_dist_add_smul_le_dist_graded (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.gradedFiltration x) (C.gradedFiltration y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.gradedFiltration x) (C.gradedFiltration y) + 2 * dist x (x.truncate2 n)) atTop
      (𝓝 (dist (C.gradedFiltration x) (C.gradedFiltration y))) := by
    simpa using ((Filtration2.tendsto_dist_truncate x).const_mul 2).const_add (dist (C.gradedFiltration x) (C.gradedFiltration y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := iInf_dist_add_smul_le_graded_of_bound C hC (Filtration2.truncate_supportedIn x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.truncate2 n) ≤
      ⨅ t : ℝ≥0, dist (x.truncate2 n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_box_le_add_dist x (t • V) (x.truncate2 n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bddBelow_dist_add_smul V x y) t, dist_triangle (x ⊞₂ t • V) (x.truncate2 n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.gradedFiltration x) (C.gradedFiltration (x.truncate2 n)) ≤ dist x (x.truncate2 n) := by
    simpa [DescendingFlag.induced_eq_graded_filtration] using C.pushforward2.lipschitz_one_transfer.dist_le_mul x (x.truncate2 n)
  linarith [dist_triangle_left (C.gradedFiltration (x.truncate2 n)) (C.gradedFiltration y) (C.gradedFiltration x)]
end DescendingFlag

theorem exists_flag_gradedFiltration_eq_coord {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.DescendingFlag) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.gradedFiltration W = C.coordinateFiltration2 v := by
  obtain ⟨n, β, mono, top, eq⟩ := Filtration2.exists_finite_step_representation hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    DescendingFlag.graded_eq_coordinate_filtration _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem exists_flag_dist_gradedFiltration_lt (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.DescendingFlag) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.gradedFiltration V) (C.coordinateFiltration2 v) < ε := by
  obtain ⟨W, fin, steps, hWApprox⟩ := V.exists_finite_step_approx hε
  obtain ⟨C, v, hC, e⟩ := exists_flag_gradedFiltration_eq_coord fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [DescendingFlag.induced_eq_graded_filtration] using C.pushforward2.lipschitz_one_transfer.dist_le_mul V W) hWApprox
end FiniteRankModel

end AuxiliaryTheory
