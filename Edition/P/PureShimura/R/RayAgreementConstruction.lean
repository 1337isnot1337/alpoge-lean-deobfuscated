/- Reading edition
Constructs the ray agreement data from implicit derivative data, using step bounds and the
analytic local inverse to relate the curve with chart coordinates.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

theorem ray_agreement_data_construction : SectionDataFromInputs := by
  intro hAnalyticInput hLocalInverse g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.arithmetic_action_preserves_curve.ne
  have hAlphaMem : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : Point3 g → archimedeanSum g → ℂ := fun y p => U.x y (C.f p)
  have hPhiAnalytic : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.hAnalytic2 (α u1) (C.sub hAlphaMem)) (C.f p)
  obtain ⟨ψ, hPsiAnalytic, hleft, hright⟩ := hLocalInverse (archimedeanSum g) φ (α u1) hPhiAnalytic (C.chart2 (α u1) hAlphaMem)
  have hPsiPhiEq : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.arithmetic_action_preserves_curve.maps hu1
  let xiCoords : (d1 ⊕ d2 → ℂ) → archimedeanSum g → ℂ := fun w p => R.ξ w (C.f p)
  have hXiCoordsAnalytic : ∀ w ∈ R.D, AnalyticAt ℂ xiCoords w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.hAnalyticMiddle w hw) (C.f p)
  have hXiCoordsEqPhi : ∀ u ∈ R.Δ, xiCoords (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [xiCoords, φ, (R.val u hu).2.1]
  have hDetAnalytic : AnalyticOnNhd ℂ (fun w => (R.hgZero2 w).det) R.D :=
    ((hAnalyticInput ℂ _ R.D).2.2 _ R.hgZero2 R.coeff_mem6).1
  have hDetNeZero : (R.hgZero2 (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, LocalChartModel.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ hAlphaMem).1)) (C.ne _ hAlphaMem).2
  let s : (d1 ⊕ d2 → ℂ) → Point3 g := fun w => ψ (xiCoords w)
  have hEventuallyLocalConditions : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.hgZero2 w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto xiCoords (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (hXiCoordsAnalytic _ hw1).continuousAt.tendsto
      rwa [hXiCoordsEqPhi u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      hPsiAnalytic.eventually_analyticAt.and
        (Filter.Eventually.and (hPsiAnalytic.continuousAt.preimage_mem_nhds
          (by rw [hPsiPhiEq]; exact C.isOpen.mem_nhds hAlphaMem)) hright)
    filter_upwards [R.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw1, hT.eventually hz,
      (hDetAnalytic _ hw1).continuousAt.eventually_ne hDetNeZero] with w hwNe3 hzw hd
    exact ⟨hwNe3, hzw.1.comp (hXiCoordsAnalytic w hwNe3), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEventuallyLocalConditions
  have hBallSubsetD : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, hVSubset, hVo, hAlphaMemV⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.arithmetic_action_preserves_curve.hAnalytic2.continuousOn.isOpen_inter_preimage R.arithmetic_action_preserves_curve.isOpen isOpen_ball
  have hIntersectionOpen : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.analytic.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have hIntersectionSubset : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    hgZero2 := R.hgZero2
    arithmetic_action_preserves_curve :=
      { isOpenDomain := isOpen_ball
        conv := convex_ball _ _
        isOpen := hIntersectionOpen
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, hAlphaMemV⟩
        hAnalytic2 := R.arithmetic_action_preserves_curve.hAnalytic2.mono hIntersectionSubset
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.arithmetic_action_preserves_curve.ind u (hIntersectionSubset hu) }
    sub := hIntersectionSubset.trans R.sub
    sigma_equivariant := fun u hu => R.sigma_equivariant u (hIntersectionSubset hu)
    hAnalyticLeft := R.hAnalyticLeft.mono hBallSubsetD
    hAnalyticMiddle := R.hAnalyticMiddle.mono hBallSubsetD
    coeff_mem6 := fun i j => (R.coeff_mem6 i j).mono hBallSubsetD
    hPolynomialLeft := fun p => by
      obtain ⟨P, hP0, hPOnD⟩ := R.hPolynomialLeft p
      exact ⟨P, hP0, fun w hw => hPOnD w (hBallSubsetD hw)⟩
    frameEquations := fun w hw => R.frameEquations w (hBallSubsetD hw)
    val := fun u hu => R.val u (hIntersectionSubset hu)
    s := s
    analytic3 := fun w hw => (hball w hw).2.1
    mem_props := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    extensionCandidates := fun u hu => by
      show ψ (xiCoords (a u)) = α u
      rw [hXiCoordsEqPhi u (hIntersectionSubset hu)]
      exact hVSubset hu.2 }⟩

end PureShimura2.FunctionalTranscendence
