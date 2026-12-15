/- Reading edition
Proves basic openness and convexity facts about polydiscs, lifts sections over polydisc
pieces of a hermitian chart, and bounds squared norms to establish the final bound stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec normSq2)
open ArithmeticModel

variable {X : Type} {n : ℕ}

private lemma polydisc_eq_pi (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) :
    polydisc basePoint32 ρ = univ.pi fun i => ball (basePoint32 i) (ρ i) := by
  ext ζ
  simp [polydisc, dist_eq_norm]

private lemma isOpen_polydisc (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : IsOpen (polydisc basePoint32 ρ) := by
  rw [polydisc_eq_pi]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convex_polydisc (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : Convex ℝ (polydisc basePoint32 ρ) := by
  rw [polydisc_eq_pi]
  exact convex_pi fun i _ => convex_ball _ _

private lemma polydisc_subset_ball {basePoint32 c : ComplexVec n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : basePoint32 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : polydisc basePoint32 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - basePoint32 i) + (basePoint32 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - basePoint32 i‖ + ‖basePoint32 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma norm_gridNode (a : Fin n → ℕ) (ζ : ComplexVec n) :
    ‖supportProduct a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [supportProduct, norm_prod, Finset.prod_filter]

private lemma ne_zero_of_gridNode_ne_zero {a : Fin n → ℕ} {ζ : ComplexVec n} (h : supportProduct a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma differentiable_mv_polynomial_eval3 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : ComplexVec n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (ComplexVec n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma isOpen_hermitianDomain (T : LocalChart3 X n) : IsOpen T.regularLocus :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma exists_lift_on_polydisc [TopologicalSpace X] (exportStage : MonomialCurveGrowth) (levelPair : MultivariableLiftExists)
    {U : BranchedDomain X n} {A : TowerConstants2 X} {T : LocalChart3 X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedFiniteCover) (hT : T.Adapted2 U)
    (hθ : T.HasBoundedLogDifference θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (hControls : A.TrivialMonodromyIffZeroSlope U θ) {basePoint32 : ComplexVec n} {ρ : Fin n → ℝ}
    (hsub : polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ polydisc basePoint32 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.recursiveStep j) (hz : A.proj j z = T.ι basePoint32) :
    ∃ τ, (T.V.pull (A.proj j)).IsLocalSection (polydisc basePoint32 ρ ∩ T.regularLocus) τ ∧ τ basePoint32 = z ∧
      ∀ ζ ∈ polydisc basePoint32 ρ ∩ T.regularLocus, A.proj j (τ ζ) = T.ι ζ := by
  have hTProp := hT.2.2
  have hmono : ∀ ζ ∈ polydisc basePoint32 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      HasLocalMonodromyProperty A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have hLineCont : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (hLineCont.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : IsAdmissibleAnalyticArc T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨hExportHol, hExportBound⟩ := exportStage n X U T θ a _ hU hT hθ hdisc
    have hOrderSumZero : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := hControls _ _ hExportHol hExportBound
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [hOrderSumZero]; simp)
  obtain ⟨-, hlift⟩ := levelPair n X A.Z A.G A.π T.ι (polydisc basePoint32 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (isOpen_polydisc basePoint32 ρ) (convex_polydisc basePoint32 ρ) (differentiable_mv_polynomial_eval3 T.V.Δ).differentiableOn
    (hTProp.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, hTauSpec, hTauProp5, hTauSpec12⟩ := hlift basePoint32 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.recursiveStep j), ⟨isOpen_polydisc basePoint32 ρ |>.inter (isOpen_hermitianDomain T), ?_, ?_⟩,
    by simp [hTauProp5], fun ζ _ => hTauSpec12 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (hTauSpec.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := hTauSpec12 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (hTProp.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (hTProp.2.2 ζ hζ.2).2⟩

private lemma normSq_le_of_chart_bound [TopologicalSpace X] (exportStage : MonomialCurveGrowth) (levelPair : MultivariableLiftExists)
    {U : BranchedDomain X n} {A : TowerConstants2 X} {T : LocalChart3 X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedFiniteCover)
    (hT : T.Adapted2 U) (hθ : T.HasBoundedLogDifference θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (hControls : A.TrivialMonodromyIffZeroSlope U θ) {j : ℕ}
    {f : A.recursiveStep j → ℂ} {M C expConst2 : ℝ}
    (hcan : ∀ ζ ∈ T.regularLocus, T.J (T.ι ζ) / supportProduct a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / supportProduct a ζ‖ ^ 2)| ≤ expConst2) (hC : 0 ≤ C * M)
    (hbound : ∀ (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) (τ : ComplexVec n → A.recursiveStep j), (∀ i, 0 < ρ i) → basePoint32 ∈ T.regularLocus →
      polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).IsLocalSection (polydisc basePoint32 ρ ∩ T.regularLocus) τ →
      (∀ ζ ∈ polydisc basePoint32 ρ ∩ T.regularLocus, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ basePoint32)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι basePoint32)) * ‖T.J (T.ι basePoint32)‖ ^ 2)
    {z : A.recursiveStep j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp expConst2 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have hDomain11 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with hxDef
  set basePoint32 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have hRLeR : T.r ≤ R := by linarith
  set s := T.r / R with hsDef
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 hRLeR
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : basePoint32 ∈ T.regularLocus := ⟨ball_subset_ball (by linarith) hball, hDomain11.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan basePoint32 hdom
  have hGridNonzero : supportProduct a basePoint32 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖basePoint32 i‖ ≤ R := by
    intro i
    have h1 : ‖basePoint32 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖basePoint32 i‖ = ‖(basePoint32 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖basePoint32 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖basePoint32 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have hRhoPos : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (ne_zero_of_gridNode_ne_zero hGridNonzero h)
    · exact one_pos
  have hRhoLe : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖basePoint32 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [hsDef]; field_simp
    · linarith
  have hRhoLeNorm : ∀ i, 0 < a i → ρ i ≤ ‖basePoint32 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r) := polydisc_subset_ball hr hball hRhoLe
  have hO : ∀ ζ ∈ polydisc basePoint32 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [hRhoLeNorm i hi]
  obtain ⟨τ, hτ, hTauProp5, hTauSpec12⟩ := exists_lift_on_polydisc exportStage levelPair hU hT hθ hControls hsub hO j z hι.symm
  have hB := hbound basePoint32 ρ τ hRhoPos hdom hsub hτ hTauSpec12
  rw [hTauProp5, hι] at hB
  rw [hι] at hκ hl
  have hProdRhoSq : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 := by
    rw [norm_gridNode, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have hJSqBound : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + expConst2) * ‖supportProduct a basePoint32‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / supportProduct a basePoint32‖ ^ 2 := by positivity
    have hLogBound : Real.log (‖T.J x / supportProduct a basePoint32‖ ^ 2) ≤ κ x + expConst2 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 hLogBound
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖supportProduct a basePoint32‖ ^ 2 := by positivity
  have hNormBound52 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp expConst2 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 ≤
        C * M * Real.exp expConst2 * Real.exp (κ x + φ x) * ‖supportProduct a basePoint32‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [hProdRhoSq]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + expConst2) * ‖supportProduct a basePoint32‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hJSqBound (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp expConst2 * Real.exp (κ x + φ x) * ‖supportProduct a basePoint32‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have hRatioPow : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [hsDef, ← inv_pow, inv_div]
  rw [hRatioPow, mul_assoc (C * M * Real.exp expConst2), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hNormBound52

theorem final_bound_step : FinalBoundStep := by
  intro hAddLaws common bound hDualReduction levelPair exportStage n N X _ U A T θ κ Λ a hU hcov hKappaCont hLambdaCont hT hControls j f hf
  obtain ⟨hfhol, hfzero, hfBound⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.IsCoveringOfDegree π (A.N j).index := (hDualReduction X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with hMDef
  have hM : ((U.pull π).mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [hMDef]
    exact (ENNReal.coe_toNNReal hfBound.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) hLambdaCont (hT γ).2.1
  choose constBound3 hConstNonneg10 hBoundFun using hSB
  choose expConst2 hExpBound33 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => constBound3 γ * M * Real.exp (expConst2 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with hKDef
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := hConstNonneg10 γ
    positivity
  have hNormBound52 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz hzCov
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz hzCov
    have h := normSq_le_of_chart_bound exportStage levelPair hU (hcov.1 γ) (hT γ).1 hControls (hExpBound33 γ)
      (mul_nonneg (hConstNonneg10 γ) M.2)
      (fun basePoint32 ρ τ h1 h2 h3 h4 h5 => hBoundFun γ _ π _ f M basePoint32 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (hzCov γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have hDomain11 := (hAddLaws.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (hAddLaws.hAddition3 n _ (U.pull π) hDomain11).2.2.2.2.2.1 f hfhol
  have hPiCont : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have hBoundCont : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((hKappaCont.comp hPiCont fun _ hz => hz).add (hLambdaCont.comp hPiCont fun _ hz => hz)).rexp
  have hCommon := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (hCommon hz) (((hfc.norm.pow 2) z hz).mono hsub) ((hBoundCont z hz).mono hsub)
    fun z' hz' => hNormBound52 z' hz'.1 hz'.2

end ArithmeticCore.MilnorWood2.OrderedLevels
