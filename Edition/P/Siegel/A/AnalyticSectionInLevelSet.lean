/- Reading edition
Shows that for a covered analytic family, a level set of a continuous function on the
image contains an analytic local section near a point where the defining polynomial does
not vanish.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

theorem exists_analytic_section_in_level_set : AnalyticLevelSection := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨basePoint, hw0⟩ : ∃ basePoint : d → ℂ, MvPolynomial.eval basePoint h ≠ 0 := by
    by_contra hEvalZero35
    push Not at hEvalZero35
    exact hS.ne (MvPolynomial.funext fun x => by simp [hEvalZero35 x])
  obtain ⟨r, hr, 𝓑, hfin, hLocalBranches, hcover⟩ := hS.loc basePoint hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, hBallSubset⟩ := Metric.isOpen_iff.1 hopen basePoint hw0
  set B : Set (d → ℂ) := ball basePoint (min r ε)
  have hBSubsetBall : B ⊆ ball basePoint r := ball_subset_ball (min_le_left _ _)
  have hEvalNeZeroOnB : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    hBallSubset (ball_subset_ball (min_le_right _ _) hw)
  have hBOpen : IsOpen B := isOpen_ball
  have hBNonempty : B.Nonempty := ⟨basePoint, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (hLocalBranches σ hσ).2 w (hBSubsetBall hw)
    obtain ⟨localSection, hSectionSpec⟩ := X.hAnalytic2 _ hp
    have hSigmaContinuousAt : ContinuousAt σ w := ((hLocalBranches σ hσ).1 w (hBSubsetBall hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp hSigmaContinuousAt
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) localSection.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ heightSubmodule g' := by
      filter_upwards [hBOpen.mem_nhds hw] with y hy
      exact (X.hAnalytic2 _ ((hLocalBranches σ hσ).2 y (hBSubsetBall hy))).2
    exact (hφ _ hSectionSpec).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → StepFiber g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have hBranchCover : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (hEvalNeZeroOnB w hw)
    obtain ⟨γ, hγ, σ, hσ, hBranchEq⟩ := hcover (w, q) hq (hBSubsetBall hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (hLocalBranches σ hσ).2 w (hBSubsetBall hw)
    have hProjEquivariant : X.pr (act5 γ (σ w).1) = act5 (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.stab ⟨γ, hγ⟩ (w, σ w) hp
    have hFirstCoordEq : q.1 = act5 γ (σ w).1 := by
      change q = actFiber γ (σ w) at hBranchEq
      rw [hBranchEq]
      rfl
    rw [hFirstCoordEq, hProjEquivariant, hinv _ _ (X.hAnalytic2 _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact hBOpen.isClosed_compl
    · exact isClosed_closure
  have hUnionEqUniv : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, hMemBranch⟩ := hBranchCover w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure hMemBranch⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc hUnionEqUniv).inter_open_nonempty B hBOpen hBNonempty
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (hLocalBranches σ hσ).1 x (hBSubsetBall hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter hBOpen).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(hLocalBranches σ hσ).2 w (hBSubsetBall hw.2), ?_⟩
    have hMemClosureImage := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have hImageSubsetSingleton : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono hImageSubsetSingleton hMemClosureImage

end Siegel2.AnalyticUniformization
