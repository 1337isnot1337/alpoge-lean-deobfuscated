/- Reading edition
Records nonnegativity of the coordinate squared norm and combines many analytic, density
and extension inputs into the main independent differential extension statement.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

theorem normSq_nonneg16 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ Hyperbolic2.normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem extension_estimate_step : TransferWeightedSliceExtension := by
  classical
  intro hSlopeInput towerSpan growthBound density schemeInputs extensionStep hExistsConstant3
  obtain ⟨c0, hc0⟩ := hExistsConstant3
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, hGood, hp, hbase, hRegular, hMass⟩ := schemeInputs (n + 1) X U hU
  have hGerm := hSlopeInput.germ (n + 1) U.Ω C hGood
  have hdom : ∀ x : U.Ω, x ∈ C.domain4 := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.IsRegularAlong h → Continuous h := by
    intro h hh
    have h1 := (hGerm.smooth ℂ h (hGerm.holomorphic_criterion h hh).1).1
    have h2 : C.domain4 = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have hNonneg : ∀ x : X, 0 ≤ exists_lattice_matrix_factorization g x := fun x => normSq_nonneg16 _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + exists_lattice_matrix_factorization g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).mass2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).singularPolynomialWeight g c m x).toNNReal
    with hM
  have hPhiProp : ∀ k, C.IsSmoothPlurisubharmonic (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.domain4, ∃ ψ : Hyperbolic2.ComplexVec (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ Hyperbolic2.leviForm2 ψ (C.p x) v := by
      intro x hx
      let G : Hyperbolic2.ComplexVec (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (hGerm.holomorphic_criterion (fun y : U.Ω => g i y) ((hRegular (g i)).1 (hg i))).2.1 x hx
      have L1 := (growthBound (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (growthBound (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic2.normSq2 (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + Hyperbolic2.normSq2 (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [hGerm.secLocal x hx] with ξ hξ
        simp only [Function.comp_apply, φ, MeasuredChart.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic2.normSq2 (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : Hyperbolic2.ComplexVec (n + 1) =>
            Real.log (1 + Hyperbolic2.normSq2 (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (hSlopeInput.second.secondDerivRules (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (hSlopeInput.second.secondDerivRules (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have hSecond := (hSlopeInput.second.secondDerivRules (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 hSecond
        rw [hSecond, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ Hyperbolic2.leviForm2 (φ k ∘ C.sec x) (C.p x) v
      rw [(hSlopeInput.second.secondDerivAdd (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l hkl x
    simp only [φ]
    have := hNonneg (x : X)
    gcongr
  have hFormula : C.HolomorphicOnSlice a fun x => f x := (extensionStep n X U C a hp).1 f hf.1
  have hWeightBound : ∀ k, C.sliceMass a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((extensionStep n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).singularPolynomialWeight g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + Hyperbolic2.normSq2 (C.p x) := by
      have := normSq_nonneg16 (C.p x); linarith
    have hd := density (f x) (exists_lattice_matrix_factorization g (x : X)) c (1 + Hyperbolic2.normSq2 (C.p x)) m (hNonneg x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + exists_lattice_matrix_factorization g (x : X)) +
            m * Real.log (1 + Hyperbolic2.normSq2 (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, MeasuredChart.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + exists_lattice_matrix_factorization g (x : X)) +
              m * Real.log (1 + Hyperbolic2.normSq2 (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [BranchedDomain.singularPolynomialWeight, BranchedDomain.slice]
          rw [← hp x]
          have h1 := (towerSpan n a).1 (C.p x)
          have h2 := normSq_nonneg16 (Fin.tail (C.p x) : Hyperbolic2.ComplexVec n)
          have h3 : Hyperbolic2.normSq2 (Fin.tail (C.p x) : Hyperbolic2.ComplexVec n) ≤
              Hyperbolic2.normSq2 (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', hFPrimeRegular, hFPrimeEq, hFPrimeSpec⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M hGood hbase hPhiProp hanti hFormula hWeightBound
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have hFEq : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have hFPrimeCont := hcont F' hFPrimeRegular
  have hGCont : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((hRegular (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => exists_lattice_matrix_factorization g (x : X) := by
    simp only [exists_lattice_matrix_factorization, Hyperbolic2.normSq2]
    exact continuous_finsetSum _ fun i _ => ((hGCont i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact hGood.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + Hyperbolic2.normSq2 (C.p x) := by
      have := normSq_nonneg16 (C.p x); linarith
    have hd := density (F' x) (exists_lattice_matrix_factorization g (x : X)) c (1 + Hyperbolic2.normSq2 (C.p x)) (m + 1) (hNonneg x) hc ht
    have hFx : F x = F' x := congrFun hFEq x
    rw [hFx]
    simp only [BranchedDomain.singularPolynomialWeight]
    rw [← hp x, ← hd]
    have hPhiFormula : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + exists_lattice_matrix_factorization g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + Hyperbolic2.normSq2 (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [MeasuredChart.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, hPhiFormula]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x from
        funext fun x => by rw [← congrFun hFEq x]]
    simp only [BranchedDomain.singularPolynomialWeight]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (exists_lattice_matrix_factorization g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + Hyperbolic2.normSq2 (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [Hyperbolic2.normSq2]
      fun_prop
    exact (hFPrimeCont.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.mass2 (fun x => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + Hyperbolic2.normSq2 a) *
        (U.slice a).mass2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).singularPolynomialWeight g c m x := by
    rw [hMass _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := hFPrimeSpec
  refine ⟨F, ⟨(hRegular F).2 (by rw [hFEq]; exact hFPrimeRegular), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨hxMem, hx0⟩ := hx
  have := hFPrimeEq ⟨x, hxMem⟩ (hdom _) (by
    rw [hp]
    simp only [affineGraphEquation]
    exact sub_eq_zero.mpr hx0)
  simp [F, hxMem]
  exact this

end ArithmeticCore.MilnorWood2.TensorValuationExtension
