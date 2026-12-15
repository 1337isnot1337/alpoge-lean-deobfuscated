/- Reading edition
Shows the overlap chart is lift independent and period one, controls countable error sets
via finite covers and j-fibres, then combines a periodic expansion hypothesis with decay
to prove constrained value vanishing.
-/

import Mathlib
import P.AdditionalResults.O.OverlapChartGrowthBounds
import P.AdditionalResults.P.PeriodicBoundedExpansionStatement
import P.AdditionalResults.A.AnalyticContinuationClassFacts
import P.AdditionalResults.E.ExtremeFieldsFromLifts
import P.AdditionalResults.E.ExtremeFieldsExistence
import P.AdditionalResults.P.PushActionIntertwining
import P.AdditionalResults.S.SectorCoverAssembly
import P.AdditionalResults.L.LatticeJInvariantProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.VanishingViaDecay

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem adjustedDegree_coords_differentiable {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => exponentialTransportMatrix θ (z i) (z k)) := by
  simp only [exponentialTransportMatrix, evalQuadratic, applyLinearComplex, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem constrainedValue_coords_differentiableOn {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => constrainedValue θ (z i) (z k)) (upperHalfProduct n) := by
  have hD : DifferentiableOn ℂ discriminantFn upperHalf := ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => discriminantFn (z i)) (upperHalfProduct n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => discriminantFn (z k)) (upperHalfProduct n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((adjustedDegree_coords_differentiable θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem overlap_chart_independent_of_lift {n : ℕ} (X : MarkedCurveParametrization n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r))
    (hθ : ∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : UpperHalfPlaneParametrization n) (γ γ' : Fin n → SL(2, ℤ)) (hg : Good X.α0 (actedBranch γ P))
    (hg' : Good X.α0 (actedBranch γ' P)) {u : ℂ} (hu : u ∈ upperHalf) :
    constrainedCoordinateValue θ i k (actedBranch γ' P) u = constrainedCoordinateValue θ i k (actedBranch γ P) u := by
  have hcomp : ∀ v ∈ upperHalf, act2 (γ' * γ⁻¹) (actedBranch γ P v) = actedBranch γ' P v := by
    intro v hWitness
    rw [ModularLieProofs.arithmeticAction_actedBranch (γ' * γ⁻¹) γ P hWitness, inv_mul_cancel_right]
  have hGrowth34 : Good X.α0 (fun v => act2 (γ' * γ⁻¹) (actedBranch γ P v)) :=
    ModularLieProofs.congr_on X.α0 hg' (fun v hWitness => (hcomp v hWitness).symm)
  have hΓ : IsClassPreserving X.α0 (γ' * γ⁻¹) := single_translate_invariance n X.α0 (γ' * γ⁻¹) (actedBranch γ P) hg hGrowth34
  have hGammaRel := automorphism_intertwines_of_extremes extreme_fields_exist n X i hi k hk hik θ hMul15 hθ (γ' * γ⁻¹) hΓ
  have hTransfer14 := constrained_value_invariant θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => hGammaRel p)
  have hz := ModularUnlikelyIntersections.I.AnalyticContinuationFacts.actedBranch_mem_product γ P hu
  show constrainedValue θ (actedBranch γ' P u i) (actedBranch γ' P u k) = constrainedValue θ (actedBranch γ P u i) (actedBranch γ P u k)
  rw [← hcomp u hu]
  exact hTransfer14 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem overlap_chart_periodic {n : ℕ} (X : MarkedCurveParametrization n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r))
    (hθ : ∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : UpperHalfPlaneParametrization n) (γ : Fin n → SL(2, ℤ)) (hg : Good X.α0 (actedBranch γ P)) {u : ℂ} (hu : u ∈ upperHalf) :
    constrainedCoordinateValue θ i k (actedBranch γ P) (u + 1) = constrainedCoordinateValue θ i k (actedBranch γ P) u := by
  have hg1 := shift_T_preserves_class n X.α0 γ P hg
  rw [← overlap_chart_independent_of_lift X hi hk hik θ hMul15 hθ P γ _ hg hg1 hu]
  simp only [constrainedCoordinateValue, ModularUnlikelyIntersections.I.AnalyticContinuationFacts.actedBranch_shift_T]

def uncoveredParameters {n : ℕ} (α0 : UpperHalfPlaneParametrization n) (𝓑 : Set (UpperHalfPlaneParametrization n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ upperHalf ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good α0 (actedBranch γ' β) ∧
    ∃ u' ∈ R, α u = actedBranch γ' β u'}

theorem jInvariant_fibre_countable (c : ℂ) : {w | w ∈ upperHalf ∧ jComplex w = c}.Countable := by
  by_cases h : {w | w ∈ upperHalf ∧ jComplex w = c}.Nonempty
  · obtain ⟨wElem, hw0, hj0⟩ := h
    have := ModularUnlikelyIntersections.I.StabilizerAlgebra.sl2z_countable
    refine (Set.countable_range fun g : SL(2, ℤ) => mobius_action g wElem).mono ?_
    rintro w ⟨hw, hj⟩
    have hJEq8 : jScaled (⟨wElem, hw0⟩ : UpperHalfPlane) = jScaled ⟨w, hw⟩ := by
      rw [← jComplex_coe, ← jComplex_coe]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds _ _ hJEq8
    refine ⟨g, ?_⟩
    show mobius_action g ((⟨wElem, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem exists_representative {n : ℕ} (C : AlgebraicCurveData n) (𝓑 : Set (UpperHalfPlaneParametrization n)) (vector_field_vanishes_of_kernel : Set (Fin n → ℂ))
    (hcov : C.V ⊆ vector_field_vanishes_of_kernel ∪ ⋃ β ∈ 𝓑, jMap '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ upperHalf) (hW : actedBranch γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ upperHalf) ∧ jMap z ∈ vector_field_vanishes_of_kernel}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, actedBranch γ P u = actedBranch γ' β u' := by
  have hz : ∀ j, actedBranch γ P u j ∈ upperHalf := Set.mem_univ_pi.1 (ModularUnlikelyIntersections.I.AnalyticContinuationFacts.actedBranch_mem_product γ P hu)
  have hV : jMap (actedBranch γ P u) ∈ C.V := by
    have e : jMap (actedBranch γ P u) = jMap (P.β u) :=
      ModularUnlikelyIntersections.P.SectorCovers.jMap_arithmeticAction ModularUnlikelyIntersections.J.complex_structure_of_siegel_point γ (fun j => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : jMap (actedBranch γ P u) ∉ vector_field_vanishes_of_kernel := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', hUSpec6, rfl⟩, hx⟩ := h
    have hExistsSL : ∀ j, ∃ g : SL(2, ℤ), actedBranch γ P u j = mobius_action g (β.β u' j) := by
      intro j
      have hb := ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β (fundStrip_subset_upper hUSpec6) j
      have hJEq8 : jScaled (⟨β.β u' j, hb⟩ : UpperHalfPlane) = jScaled ⟨actedBranch γ P u j, hz j⟩ := by
        rw [← jComplex_coe, ← jComplex_coe]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds _ _ hJEq8
      refine ⟨g, ?_⟩
      show actedBranch γ P u j = mobius_action g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ← hg]
    choose γ' hγ' using hExistsSL
    exact ⟨β, hβ, γ', u', hUSpec6, funext hγ'⟩

theorem errorSet_countable {n : ℕ} (X : MarkedCurveParametrization n) (𝓑 : Set (UpperHalfPlaneParametrization n)) (hBFinite : 𝓑.Finite)
    (hOver6 : ∀ β ∈ 𝓑, Over β X.C) (vector_field_vanishes_of_kernel : Set (Fin n → ℂ)) (hV0 : vector_field_vanishes_of_kernel.Finite)
    (hcov : X.C.V ⊆ vector_field_vanishes_of_kernel ∪ ⋃ β ∈ 𝓑, jMap '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n)
    (hP : Over P X.C) (hg : Good X.α0 (actedBranch γ P)) : (uncoveredParameters X.α0 𝓑 (actedBranch γ P)).Countable := by
  classical
  have := ModularUnlikelyIntersections.I.StabilizerAlgebra.sl2z_countable
  have : Countable 𝓑 := hBFinite.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ upperHalf) ∧ jMap z ∈ vector_field_vanishes_of_kernel} with hCast2
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => jInvariant_fibre_countable (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨jMap z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (actedBranch γ P) (fun p => actedBranch p.1 p.2.1)
  have hA : ∀ m, IsModularCurveFamily X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, hOver6 _ p.2.2, rfl⟩
  let coverPred : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    actedBranch γ P u = actedBranch p.1 p.2.1 v
  have hPredOfNotMem : ∀ u ∈ upperHalf, actedBranch γ P u ∉ W → coverPred u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', hUSpec6, he⟩ := exists_representative X.C 𝓑 vector_field_vanishes_of_kernel hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', hUSpec6, he⟩
  let pick : ℂ → ι := fun u => if h : coverPred u then some (Classical.choose h) else none
  have hPickEq : ∀ u, (h : coverPred u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have hPickPreimg : ∀ u ∈ upperHalf, actedBranch γ P u ∉ W → ∃ v ∈ upperHalf, A (pick u) v = actedBranch γ P u := by
    intro u hu hW'
    have h := hPredOfNotMem u hu hW'
    obtain ⟨v, hvMem6, hWitness⟩ := Classical.choose_spec h
    refine ⟨v, fundStrip_subset_upper hvMem6, ?_⟩
    rw [hPickEq u h]
    exact hWitness.symm
  have hS : X.C.S.Nonempty := X.indicesNonempty.mono X.indicesSubset
  have hc := countable_exceptional_set n X.C X.α0 (actedBranch γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W upperHalf pick hW
    subset_rfl hPickPreimg
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', hGrowth34⟩ := hcon
  have h := hPredOfNotMem u hu hW'
  obtain ⟨v, hvMem6, hWitness⟩ := Classical.choose_spec h
  rw [hPickEq u h] at hGrowth34
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, hGrowth34,
    v, hvMem6, hWitness⟩


theorem constrained_value_vanishes_of_q_expansion (hC : PeriodicBoundedQExpansion) : ModularUnlikelyIntersections.I.LinearDependence := by
  intro n X i hi k hk hik θ hMul15 hθ
  classical
  have hS : X.C.S.Nonempty := X.indicesNonempty.mono X.indicesSubset
  obtain ⟨𝓑, hBProp, hOver6, vector_field_vanishes_of_kernel, hV0, hcov⟩ := ModularUnlikelyIntersections.P.finite_sector_cover_holds n X.C hS
  set G : Set (UpperHalfPlaneParametrization n) := {β | β ∈ 𝓑 ∧ ∃ γ, Good X.α0 (actedBranch γ β)} with hGEq2
  have hGf : G.Finite := hBProp.subset fun β h => h.1
  let chooseGamma : UpperHalfPlaneParametrization n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, Good X.α0 (actedBranch γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, Good X.α0 (actedBranch (chooseGamma β) β) := by
    intro β hβ
    simp only [chooseGamma, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have hExistsDiff : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ upperHalf, g (hIdem4 u) = constrainedCoordinateValue θ i k (actedBranch (chooseGamma β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := overlap_chart_bounded_decay θ i k (chooseGamma β) β
    exact hC _ K (ModularUnlikelyIntersections.I.AnalyticContinuationFacts.differentiable_on_comp_parametrization ⟨_, β, hOver6 β hβ.1, rfl⟩ (constrainedValue_coords_differentiableOn θ i k))
      (fun u hu => overlap_chart_periodic X hi hk hik θ hMul15 hθ β (chooseGamma β) (hγs β hβ) hu) hK
  choose! g hgd hControl4 using hExistsDiff
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq hQMax using hmax
  have hNotCountable : ¬ upperHalf.Countable :=
    ModularUnlikelyIntersections.I.StabilizerAlgebra.not_countable_of_open_nonempty ModularUnlikelyIntersections.I.StabilizerAlgebra.is_open_upper_half_plane2 ⟨Complex.I, by simp [upperHalf]⟩
  have hAlphaRefl : Good X.α0 (actedBranch 1 X.α0) := by rw [actedBranch_one]; exact same_class_refl X.α0
  have hGNonempty : G.Nonempty := by
    have hc := errorSet_countable X 𝓑 hBProp hOver6 vector_field_vanishes_of_kernel hV0 hcov 1 X.α0 X.overBase hAlphaRefl
    have hns : ¬ upperHalf ⊆ uncoveredParameters X.α0 𝓑 (actedBranch 1 X.α0) := fun h => hNotCountable (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, hNotCover⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good X.α0 (actedBranch γ' β) ∧
        ∃ u' ∈ R, actedBranch 1 X.α0 u = actedBranch γ' β u' := by
      by_contra hcon
      exact hNotCover ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨betaMax, hBetaMaxMem, hBetaMax⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf hGNonempty
  set M : ℝ := ‖g betaMax (q betaMax)‖ with hM
  have hNormLeM : ∀ β ∈ G, ∀ u' ∈ R, ‖constrainedCoordinateValue θ i k (actedBranch (chooseGamma β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← hControl4 β hβ u' (fundStrip_subset_upper hu')]
    have hq' : hIdem4 u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_expTwoPiI2, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (hQMax β hβ hq').trans (hBetaMax β hβ)
  have hUniform6 : ∀ (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), ∀ u ∈ upperHalf,
      u ∉ uncoveredParameters X.α0 𝓑 (actedBranch γ P) → ‖constrainedCoordinateValue θ i k (actedBranch γ P) u‖ ≤ M := by
    intro γ P u hu hNotCover
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good X.α0 (actedBranch γ' β) ∧
        ∃ u' ∈ R, actedBranch γ P u = actedBranch γ' β u' := by
      by_contra hcon
      exact hNotCover ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', hUSpec6, he⟩ := this
    have hBetaMemG : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : constrainedCoordinateValue θ i k (actedBranch γ P) u = constrainedCoordinateValue θ i k (actedBranch γ' β) u' := by
      simp only [constrainedCoordinateValue, he]
    rw [e1, overlap_chart_independent_of_lift X hi hk hik θ hMul15 hθ β (chooseGamma β) γ' (hγs β hBetaMemG) hg' (fundStrip_subset_upper hUSpec6)]
    exact hNormLeM β hBetaMemG u' hUSpec6
  have hCoverMax := errorSet_countable X 𝓑 hBProp hOver6 vector_field_vanishes_of_kernel hV0 hcov (chooseGamma betaMax) betaMax (hOver6 betaMax hBetaMaxMem.1) (hγs betaMax hBetaMaxMem)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g betaMax q0‖ ≤ M := by
    intro q0 hqMem
    by_contra hlt
    push Not at hlt
    have hUnionCountable : ({0} ∪ hIdem4 '' uncoveredParameters X.α0 𝓑 (actedBranch (chooseGamma betaMax) betaMax) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (hCoverMax.image hIdem4)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g betaMax) ⁻¹' Set.Ioi M) :=
      (hgd betaMax hBetaMaxMem).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨qVal, ⟨hMemOpen, hNotMemQ⟩, hNotUnion⟩ :=
      (hUnionCountable.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, hqMem, hlt⟩
    have hqNeZero : qVal ≠ 0 := fun h => hNotUnion (Or.inl h)
    set invQ := Function.Periodic.invQParam 1 qVal with hQEq4
    have he : hIdem4 invQ = qVal := by
      rw [expTwoPiI_eq_qParam]
      exact Function.Periodic.qParam_right_inv one_ne_zero hqNeZero
    have hu2 : invQ ∈ upperHalf := by
      show 0 < invQ.im
      rw [hQEq4, Function.Periodic.im_invQParam]
      have h1 : ‖qVal‖ < 1 := by simpa [mem_ball, dist_zero_right] using hMemOpen
      have h2 : 0 < ‖qVal‖ := norm_pos_iff.2 hqNeZero
      have h3 : Real.log ‖qVal‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have hNotError : invQ ∉ uncoveredParameters X.α0 𝓑 (actedBranch (chooseGamma betaMax) betaMax) := fun h => hNotUnion (Or.inr ⟨invQ, h, he⟩)
    have hb := hUniform6 (chooseGamma betaMax) betaMax invQ hu2 hNotError
    rw [← hControl4 betaMax hBetaMaxMem invQ hu2, he] at hb
    exact absurd hNotMemQ (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd betaMax hBetaMaxMem) (closedBall_subset_ball hr1 (hq betaMax hBetaMaxMem)) (fun q hq => hball q hq)
  set κ : ℂ := g betaMax (q betaMax) with hκ
  have hEqKappa : ∀ u ∈ upperHalf, constrainedCoordinateValue θ i k (actedBranch (chooseGamma betaMax) betaMax) u = κ := by
    intro u hu
    rw [← hControl4 betaMax hBetaMaxMem u hu]
    exact hconst (ModularUnlikelyIntersections.P.SectorCovers.exp_two_pi_i_mem_unit_ball2 hu)
  let F : (Fin n → ℂ) → ℂ := fun z => constrainedValue θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (upperHalfProduct n) := (constrainedValue_coords_differentiableOn θ i k).sub_const κ
  have h0 : ∀ u ∈ upperHalf, F (X.α0.β u) = 0 := by
    refine ((hγs betaMax hBetaMaxMem) F hF).1 fun u hu => ?_
    show constrainedCoordinateValue θ i k (actedBranch (chooseGamma betaMax) betaMax) u - κ = 0
    rw [hEqKappa u hu, sub_self]
  obtain ⟨⟨baseObj, dataRec, -, hg1, e1, he1, hx1⟩, -⟩ := extreme_fields_exist n X i hi
  have h1 : ∀ u ∈ upperHalf, constrainedCoordinateValue θ i k (actedBranch baseObj dataRec) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have hOneLeE : 1 ≤ dataRec.e i := by
    have h := congrFun hx1 0
    simp only [translationField, exists_lattice_matrix_factorization, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have hEEqZero : dataRec.e i = 0 := by omega
    rw [hEEqZero] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := overlap_chart_bounded_decay θ i k baseObj dataRec
  have hKappaEqZero : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ upperHalf := by simp [upperHalf, hy]
      have := hK hOneLeE _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, hKappaEqZero, sub_zero] at this
  exact this

end

end ModularUnlikelyIntersections.I.VanishingViaDecay
