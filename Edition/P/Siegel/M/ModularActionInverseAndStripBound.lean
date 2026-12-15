/- Reading edition
Bounds an auxiliary function on the strip |Re u| ≤ 1, Im u ≥ 1 by 5·Im u, proves the
inverse cancellation laws for the modular action, and assembles an action theorem.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma strip_function_bounds {u : ℂ} (hReLe6 : |u.re| ≤ 1) (hImGe : 1 ≤ u.im) :
    0 ≤ ackermannBound2 u ∧ ackermannBound2 u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have hReSqLeOne : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp hReLe6
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [ackermannBound2, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 hImGe) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma action_inv_apply_action (action_identities_hold : ActionCocycleIdentities) {g : ℕ} {γ : SubFamily g} {v : Point3 g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : act5 γ⁻¹ (act5 γ v) = v := by
  have h := (((action_identities_hold g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (action_identities_hold g v).1] at h
  exact h.symm

private lemma action_apply_action_inv (action_identities_hold : ActionCocycleIdentities) {g : ℕ} {γ : SubFamily g} {v : Point3 g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : act5 γ (act5 γ⁻¹ v) = v := by
  have h := action_inv_apply_action action_identities_hold (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem modular_action_main_assembly : CuspLogBoundFromInputs := by
  intro action_identities_hold hBetaExists hMapInput g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨hPhiCondition, hRest6, hPhiEstimate⟩ := hφ.tagCoordMap
  have hI : I ∈ upperHalf := by simp [upperHalf]
  obtain ⟨r, hr, 𝓑, hFinite16, hLocalSections, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! linearForm14 hFormSpec2 using hMapInput g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ hFinite16.toFinset, |linearForm14 (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ hFinite16.toFinset, |linearForm14 (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have hLogANonneg : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨hPhiCondition * Real.log A + 3 * hPhiCondition, fun u hReLe6 hImGe q hq => ?_⟩
  have hu : u ∈ upperHalf := show 0 < u.im by linarith
  obtain ⟨β, hBetaMem6, hBetaCondition, hBetaGraphMem⟩ := hBetaExists g d e h S Γ hS f hf hfh u hu q hq
  subst hBetaCondition
  have hCenterMemBall : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, hSectionRelation⟩ := hcov _ (hBetaGraphMem I hI) hCenterMemBall
  have hBetaEq3 : β I = actFiber γ (σ (f I)) := hSectionRelation
  have hInvGammaMem : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ upperHalf, (f v, actFiber γ⁻¹ (β v)) ∈ S := fun v hWitness => hS.exists_stabilize_of_monotone _ hInvGammaMem _ (hBetaGraphMem v hWitness)
  have hSectionGraphMem : (f I, σ (f I)) ∈ S := (hLocalSections σ hσ).2 _ hCenterMemBall
  have hbase : act5 γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [hBetaEq3]
    exact action_inv_apply_action action_identities_hold ((hS.mem _ hSectionGraphMem).2 γ hγ)
  let α : ℂ → Point3 g' := fun v => X.pr (act5 γ⁻¹ (β v).1)
  have hAnalytic15 : AnalyticOnNhd ℂ α upperHalf := by
    intro v hWitness
    have hden := (hS.mem _ (hBetaGraphMem v hWitness)).2 _ hInvGammaMem
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (hBetaMem6 v hWitness)
    have ha : AnalyticAt ℂ (act5 γ⁻¹) (β v).1 := ((action_identities_hold g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => act5 γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (act5 γ⁻¹ (β v).1) := (X.hAnalytic2 _ (hS' v hWitness)).1
    exact hp.comp (f := fun y => act5 γ⁻¹ (β y).1) hc
  have hMapsTo3 : Set.MapsTo α upperHalf (heightSubmodule g') := fun v hWitness => (X.hAnalytic2 _ (hS' v hWitness)).2
  have hSectionProjMem : X.pr (σ (f I)).1 ∈ heightSubmodule g' := (X.hAnalytic2 _ hSectionGraphMem).2
  have hAlphaBaseEq : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have hAlphaEstimate := hFormSpec2 _ hSectionProjMem α hAnalytic15 hMapsTo3 hAlphaBaseEq u hu
  have hPhiProjEq : φ (X.pr (β u).1) = φ (α u) := by
    have hGammaInvCancel : act5 γ (act5 γ⁻¹ (β u).1) = (β u).1 :=
      action_apply_action_inv action_identities_hold ((hS.mem _ hq).2 _ hInvGammaMem)
    have he := X.stab ⟨γ, hγ⟩ (f u, actFiber γ⁻¹ (β u)) (hS' u hu)
    dsimp only [actFiber] at he
    rw [hGammaInvCancel] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (hMapsTo3 hu)
  obtain ⟨hSizeNonneg, hSizeLeFiveIm⟩ := strip_function_bounds hReLe6 hImGe
  have hy : 0 < u.im := hu
  have hSectionTermLeSum : |linearForm14 (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ hFinite16.toFinset, |linearForm14 (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |linearForm14 (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (hFinite16.mem_toFinset.2 hσ)
  have hOneLeImCube : 1 ≤ u.im ^ 3 := one_le_pow₀ hImGe
  have hbound : ∀ i j, |imagPartMatrix (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have hSizeCubeLe : ackermannBound2 u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ hSizeNonneg hSizeLeFiveIm 3
    have h1 : linearForm14 (X.pr (σ (f I)).1) * ackermannBound2 u ^ 3 ≤ |linearForm14 (X.pr (σ (f I)).1)| * ackermannBound2 u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hSizeNonneg 3)
    have h2 : |linearForm14 (X.pr (σ (f I)).1)| * ackermannBound2 u ^ 3 ≤ |linearForm14 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left hSizeCubeLe (abs_nonneg _)
    have h3 : |linearForm14 (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ hFinite16.toFinset, |linearForm14 (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |imagPartMatrix (α u) i j| ≤ linearForm14 (X.pr (σ (f I)).1) * ackermannBound2 u ^ 3 := hAlphaEstimate i j
      _ ≤ |linearForm14 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have hPhiAlphaBound := hPhiEstimate (α u) (hMapsTo3 hu) _ hX2 hbound
  have hLogMulCube : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have hLogImNonneg : 0 ≤ Real.log u.im := Real.log_nonneg hImGe
  rw [hPhiProjEq]
  rw [hLogMulCube] at hPhiAlphaBound
  nlinarith [mul_nonneg (mul_nonneg hRest6 hLogANonneg) hLogImNonneg]

end Siegel2.AnalyticUniformization
