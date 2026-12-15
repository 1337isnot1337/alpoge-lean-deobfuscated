/- Reading edition
Defines the union of coordinate images of compatible lifts and shows, using swapped
interval data, that upper half plane points in its closure are interior, yielding density.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticContinuationClassFacts
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.AnalyticContinuationFacts

open Metric Topology Filter
open scoped MatrixGroups

def goodLocus2 {n : ℕ} (X : MarkedCurveParametrization n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : IsModularCurveFamily X.C α ∧ Good X.α0 α), (fun u => α u i) '' upperHalf

theorem open_nonempty_not_countable {O : Set ℂ} (hO : IsOpen O) (hNonzero : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO hNonzero
  exact hx2 hx1

theorem actedBranch_coord_continuousOn {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (i : Fin n) :
    ContinuousOn (fun u => actedBranch γ P u i) upperHalf :=
  fun u hu => ((differentiableAt_pi.1 (actedBranch_differentiableAt γ P hu) i).continuousAt).continuousWithinAt

theorem changeCoordinates_one_apply (w : ℂ) : mobius_action 1 w = w := by simp [mobius_action]

theorem exists_ball_in_closure (hProperty : ModularUnlikelyIntersections.P.PuncturedNeighborhoodParametrization) {n : ℕ} (X : MarkedCurveParametrization n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (hZ0Mem3 : z0 ∈ upperHalf) (hK : z0 ∈ closure (goodLocus2 X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (goodLocus2 X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, overBase, hcov, hsurj⟩ := hProperty n X.C i hi z0 hZ0Mem3
  obtain ⟨b, hbMem, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have hMemUnion : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsModularCurveFamily X.C α ∧ Good X.α0 α),
      (fun u => α u i) '' upperHalf := hbMem
  obtain ⟨α, ⟨hα, hAlphaProp⟩, hbMem4⟩ := Set.mem_iUnion₂.1 hMemUnion
  obtain ⟨u1, hu1, rfl⟩ := hbMem4
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := upperHalf ∩ (fun u => actedBranch γ P u i) ⁻¹' ball z0 ρ with hN
  have hNOpen : IsOpen N :=
    (actedBranch_coord_continuousOn γ P i).isOpen_inter_preimage ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane isOpen_ball
  have hu1N : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have hZ0Fiber := coordinate_fibre_countable γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ upperHalf ∧ actedBranch γ P u i = z0} with hO
  have hONotCountable : ¬ O.Countable := by
    intro hc
    apply open_nonempty_not_countable hNOpen ⟨u1, hu1N⟩
    refine (hc.union hZ0Fiber).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ upperHalf ∧ actedBranch γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have hOCover : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      actedBranch γ P u = act2 γ' (β.β u') := by
    intro u hu
    have huH : u ∈ upperHalf := hu.1.1
    have hNonzero : actedBranch γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (actedBranch γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (actedBranch_mem_product γ P huH)
    · show jMap (act2 γ (P.β u)) ∈ X.C.V
      rw [ModularUnlikelyIntersections.P.SectorCovers.jMap_arithmeticAction ModularUnlikelyIntersections.J.complex_structure_of_siegel_point γ
        (fun k => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 hNonzero)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => actedBranch m.2 m.1.1
  have hA : ∀ m, IsModularCurveFamily X.C (A m) := fun m => ⟨m.2, m.1.1, overBase _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ upperHalf, A m v = actedBranch γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := hOCover u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', fundStrip_subset_upper hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hONotCountable (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ upperHalf, A m v = actedBranch γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick hPick using hex
  have hc := ModularUnlikelyIntersections.I.countable_exceptional_set n X.C X.α0 (actedBranch γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ hAlphaProp
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (hPick u hu).2)
  obtain ⟨u, huMem, hgu⟩ : ∃ u ∈ O, Good X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (actedBranch γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ Good X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact hONotCountable (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, hvMem, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsModularCurveFamily X.C α ∧ Good X.α0 α), (fun u => α u i) '' upperHalf
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, hvMem, ?_⟩
    show mobius_action ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(hPick u huMem).1, hvw]
    exact changeCoordinates_one_apply w

theorem mem_interior_closure (hProperty : ModularUnlikelyIntersections.P.PuncturedNeighborhoodParametrization) {n : ℕ} (X : MarkedCurveParametrization n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ upperHalf) (hK : z ∈ closure (goodLocus2 X i)) : z ∈ interior (closure (goodLocus2 X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_in_closure hProperty X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end ModularUnlikelyIntersections.I.AnalyticContinuationFacts

namespace ModularUnlikelyIntersections.I

open ModularUnlikelyIntersections.I.AnalyticContinuationFacts

theorem class_coordinates_dense_of_swap (hProperty : ModularUnlikelyIntersections.P.PuncturedNeighborhoodParametrization) : GrowthCoordinateDensity := by
  intro n X i hi
  show upperHalf ⊆ closure (goodLocus2 X i)
  have hsub : closure (interior (closure (goodLocus2 X i))) ∩ upperHalf ⊆ interior (closure (goodLocus2 X i)) := by
    rintro z ⟨hz, hIMem8⟩
    exact mem_interior_closure hProperty X hi hIMem8
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ upperHalf := by
    show 0 < Complex.I.im
    simp
  have hIMem8 : X.α0.β Complex.I i ∈ upperHalf := ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper _ hI i
  have hBetaIMem : X.α0.β Complex.I i ∈ goodLocus2 X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsModularCurveFamily X.C α ∧ Good X.α0 α), (fun u => α u i) '' upperHalf
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨isAdaptedLift_base X.C X.α0 X.overBase, same_class_refl X.α0⟩, Complex.I, hI, rfl⟩
  have hNonzero : (upperHalf ∩ interior (closure (goodLocus2 X i))).Nonempty :=
    ⟨_, hIMem8, mem_interior_closure hProperty X hi hIMem8 (subset_closure hBetaIMem)⟩
  exact (ModularUnlikelyIntersections.A.AnalyticFoundations.isPreconnected_upper.subset_of_closure_inter_subset isOpen_interior hNonzero
    hsub).trans interior_subset

end ModularUnlikelyIntersections.I
