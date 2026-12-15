/- Reading edition
Combines circle power identities, column transport and the conjugation formula for uniform
twists to establish the rotation shift property.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open _root_.ArithmeticCore.MilnorWood2.Order Monodromy Complex

private theorem eventually_circle_of_nhds {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circleMap_zpow {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem exp_add_int_mul_two_pi_I2 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem eq_conj_of_trivial_shift {d m : ℕ} {φ : MulAut (Order.InvolutionGroup d)}
    (h : isColorTwist (fun _ => 0) m φ) : φ = MulAut.conj ((subsetWord Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, colorClass (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [colorClass]
  have hφ : φ.toMonoidHom = (MulAut.conj ((subsetWord Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

private theorem continuous_matrixGadget {X : Type*} [TopologicalSpace X] {k d : ℕ} {f : X → Good k d}
    (hf : Continuous f) : Continuous fun x => (f x).degreeSteps := by
  unfold Good.degreeSteps
  exact ((continuous_snd.comp continuous_subtype_val).comp hf).subtype_mk _

theorem rotation_shift_of_column_twists : RotationShiftStep := by
  intro hOrderData _ _ hCellInput hCellEstimate hLocalInput pairedShear hCellReduction hShearInput hSeparatedReduction k d Q A Ω v
    hR u e hu hcusp
  have hCellBound := hCellEstimate k (d + 2)
  have hActionCont : Continuous fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2 :=
    continuousOn_univ.1 hCellBound.1.continuousOn
  obtain ⟨η, L, a, β, hEstimate⟩ := pairedShear k (d + 2) (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2), u' = fun s => WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * I)) (u s) :=
    ⟨_, rfl⟩
  have hUContAtZero : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2)
      (f := fun s => (exp (η * I), u s)) hActionCont.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have hUNotCusp : ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u' := fun h =>
    hcusp ((hCellBound.2 (u 0) (exp (η * I))).2.2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have hShearEstimate : IsExceptionalStripPartition (u' 0) L a β := by rw [hu']; exact hEstimate
  obtain ⟨-, O, hO, hcols⟩ := hCellReduction k d Q (u' 0) L a β hShearEstimate
  have hoff := hSeparatedReduction k d Q u' L a β v hUContAtZero hShearEstimate hUNotCusp
  filter_upwards [eventually_circle_of_nhds hu.eventually_analyticAt,
    eventually_circle_of_nhds (hUContAtZero.eventually_mem hO), eventually_circle_of_nhds hoff,
    self_mem_nhdsWithin] with r han hInDomain5 hDecomp48 (hr : 0 < r)
  intro x g hx0 hx hG
  have hCircleGrowth : ∀ θ, (u (circleMap 0 r θ)).Good := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((hCellBound.2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.2.1 h
  have hCircleCont : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → Good k (d + 2),
      (∀ z θ, (V z θ).1 = WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp z) (u (circleMap 0 r θ))) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((hCellBound.2 _ _).2.2.2.1 (exp_ne_zero z)).2.2.2 (hCircleGrowth θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) hActionCont
        ((continuous_exp.comp continuous_fst).prodMk (hCircleCont.comp continuous_snd))).subtype_mk _⟩
  have hVWellDefined : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have hExpEqOfPeriod : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact exp_add_int_mul_two_pi_I2 z' n
  have hCirclePeriodic : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → Good k (d + 2) := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let auxX : ℝ × ℝ → Good k (d + 2) := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have hHCont : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have hAuxXCont : Continuous auxX :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have hHStart : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, circleMap_zpow hr θ e]
    congr 2
    push_cast
    ring)
  have hHEndpoints : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    hVWellDefined _ _ _ _ (hExpEqOfPeriod _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact hCirclePeriodic 0)
  have hHEnd : ∀ θ, H (θ, 1) = auxX (θ, θ) := fun θ =>
    hVWellDefined _ _ _ _ (by congr 1; push_cast; ring) rfl
  have hDiagonalProperty : hasLiftWithMonodromy A (fun θ => auxX (θ, θ)) g := by
    have h := (hLocalInput _ A g).2 H hHCont hHEndpoints
      (by rw [show (fun θ => H (θ, 0)) = x from funext hHStart]; exact hG)
    rwa [show (fun θ => H (θ, 1)) = fun θ => auxX (θ, θ) from funext hHEnd] at h
  have hAuxOriginMem : auxX (0, 0) ∈ Ω := by
    have hHZeroCont : Continuous fun t : ℝ => H (0, t) :=
      hHCont.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range hHZeroCont).subset_isClopen hR.1 ⟨x 0, ⟨0, hHStart 0⟩, hx0⟩
    rw [← hHEnd 0]
    exact hsub ⟨1, rfl⟩
  have hOrderSpec := hOrderData (SeparableCoeffs (d + 2)) (MulAut (Order.InvolutionGroup (d + 2))) Q.R.K Q.R.cocycle
  let coeffPath : ℝ → SeparableCoeffs (d + 2) := fun θ => (V (((θ + η : ℝ) : ℂ) * I) 0).degreeSteps
  have hCoeffPathCont : Continuous coeffPath := continuous_matrixGadget
    (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have hCoeffPathPeriodic : Function.Periodic coeffPath (2 * Real.pi) := fun θ =>
    congrArg Good.degreeSteps (hVWellDefined _ _ _ _ (hExpEqOfPeriod _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (hOrderSpec.1 coeffPath hCoeffPathCont).1.exists
  have hy1 : ∀ θ : ℝ,
      (coeffPath θ).1 = (WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (θ * I)) (V (((0 + η : ℝ) : ℂ) * I) 0).1).2 := fun θ => by
    show (V _ 0).1.2 = _
    rw [hV, hV, ← (hCellBound.2 _ _).2.1, ← exp_add]
    congr 3
    push_cast
    ring
  have hZeroCell : isColorTwist (fun _ => 0) k g1 := by
    refine hCellInput (d + 2) Q.R coeffPath (fun _ => 0) (fun _ => 0) k g1 hCoeffPathCont monotone_const
      (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : monicPolyOfCoeffs (V (((0 + η : ℝ) : ℂ) * I) 0).1.2 = ∏ i, (X - C (Q.R.y (coeffPath 0) i)) :=
      Q.R.prod (coeffPath 0)
    rw [hy1 θ, (hCellBound.2 _ (exp (θ * I))).2.2.1 _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have hCellConsequence := eq_conj_of_trivial_shift hZeroCell
  have hHolomorphicPow : IsRegularAlong Q.R.K (fun θ => (auxX (θ, 0)).degreeSteps) (g1 ^ e) := (hOrderSpec.1 coeffPath hCoeffPathCont).2 g1 hCoeffPathPeriodic hg1 e
  have hAuxVerticalCont : Continuous fun θ : ℝ => auxX (0, θ) :=
    hAuxXCont.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (hOrderSpec.1 (fun θ => (auxX (0, θ)).degreeSteps) (continuous_matrixGadget hAuxVerticalCont)).1.exists
  have hAuxVerticalFst : ∀ θ, (auxX (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol, -⟩ := hcols (auxX (0, 0)) (by rw [hAuxVerticalFst]; exact hInDomain5 0)
  have hfix := hShearInput k (d + 2) Q.R (fun θ => auxX (0, θ)) L a col g' hEstimate.1 hAuxVerticalCont
    (fun θ => (hcols (auxX (0, θ)) (by rw [hAuxVerticalFst]; exact hInDomain5 θ)).imp fun _ h => h.1) hcol hg'
  have huniv : g' (subsetWord Finset.univ) = subsetWord Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have hCoeffTransfer := hOrderSpec.2 (fun p => (auxX p).degreeSteps) (g1 ^ e) g' (continuous_matrixGadget hAuxXCont)
    (fun p => congrArg Good.degreeSteps (hVWellDefined _ _ _ _
      (hExpEqOfPeriod _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Good.degreeSteps (hVWellDefined _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact hCirclePeriodic p.2))) hHolomorphicPow hg'
  obtain ⟨n, t, hw⟩ := hDecomp48 0 (auxX (0, 0)) col (hAuxVerticalFst 0) hcol
  refine (hR.2 (fun θ => auxX (θ, θ)) (g' * g1 ^ e) g
    (hAuxXCont.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) hAuxOriginMem hCoeffTransfer.2 hDiagonalProperty).2 _ e hw ?_
  have hY : g' ((subsetWord Finset.univ ^ k)⁻¹ ^ e) = (subsetWord Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (subsetWord Finset.univ ^ n * subsetWord {j | col j ≤ t}) =
      subsetWord Finset.univ ^ n * subsetWord {j | col j ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have hInvPowEq : (subsetWord (Finset.univ : Finset (Fin (d + 2))) ^ k)⁻¹ ^ e =
      (subsetWord Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, hCellConsequence, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    hInvPowEq, inv_inv]

end ArithmeticCore.MilnorWood2.RootMonodromy
