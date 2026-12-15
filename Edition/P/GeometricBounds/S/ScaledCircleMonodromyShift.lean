/- Reading edition
Combines exponential formulas for integer powers on circles with column rotation and
adapted prefixes to establish the monodromy shift under scaling.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open _root_.ArithmeticCore.MilnorWood2.Order Monodromy RootMonodromy Complex

private theorem eventually_forall_circleMap {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circleMap_zpow_eq_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem exp_add_int_mul_two_pi_I2 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem zero_column_rotation_eq_conj {d m : ℕ} {φ : MulAut (Order.InvolutionGroup d)}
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

theorem scaled_circle_monodromy_shift : ScaledCircleMonodromyShiftStep := by
  intro hAssembled hCurveBase hCurveAux hBaseStep4 hCurveEstimate hFixed34 hCurveData hBaseData7 k d n Q A Ω v
    hR u e hu hcusp
  have hAuxInst := hCurveAux k (d + 2) n
  have hScaleCont : Continuous fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1 :=
    continuousOn_univ.1 hAuxInst.1.continuousOn
  have hAllCont : Continuous Q.all := (hBaseStep4 k d n Q).1
  obtain ⟨η, L, a, β, hEstimate⟩ := hCurveEstimate k (d + 2) n (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → MarkedPlanePresentation k (d + 2) n, u' = fun s => (u s).scale_transfer_props (exp (η * I)) :=
    ⟨_, rfl⟩
  have hUContAtZero : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1)
      (f := fun s => (exp (η * I), u s)) hScaleCont.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have huNotCusp : ¬MarkedPlanePresentation.HasSeparatedExceptionalFiber u' := fun h =>
    hcusp ((hAuxInst.2 (u 0) (exp (η * I))).2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have hEstimateU : SplitDataWithMarkedPoints (u' 0) L a β := by rw [hu']; exact hEstimate
  obtain ⟨O, hO, hcols⟩ := hCurveData k d n Q (u' 0) L a β hEstimateU
  have hoff := hBaseData7 k d n Q u' L a β v hUContAtZero hEstimateU huNotCusp
  filter_upwards [eventually_forall_circleMap hu.eventually_analyticAt,
    eventually_forall_circleMap (hUContAtZero.eventually_mem hO), eventually_forall_circleMap hoff,
    self_mem_nhdsWithin] with r han hRegionMem hColExists (hr : 0 < r)
  intro x g hx0 hx hG
  have hCircleGrowth : ∀ θ, (u (circleMap 0 r θ)).Good := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((hAuxInst.2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.1.1 h
  have hCircleCont : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → AdmissibleParameters2 k (d + 2) n,
      (∀ z θ, (V z θ).1 = (u (circleMap 0 r θ)).scale_transfer_props (exp z)) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((hAuxInst.2 _ _).2.2.1 (exp_ne_zero z)).2.1.2 (hCircleGrowth θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) hScaleCont
        ((continuous_exp.comp continuous_fst).prodMk (hCircleCont.comp continuous_snd))).subtype_mk _⟩
  have hVWellDefined : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have hExpEqOfPeriod : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact exp_add_int_mul_two_pi_I2 z' n
  have hCirclePeriodic : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → AdmissibleParameters2 k (d + 2) n := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let pathMap : ℝ × ℝ → AdmissibleParameters2 k (d + 2) n := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have hHCont : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have hAuxXCont : Continuous pathMap :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have hHStart : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, circleMap_zpow_eq_exp hr θ e]
    congr 2
    push_cast
    ring)
  have hHEndpoints : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    hVWellDefined _ _ _ _ (hExpEqOfPeriod _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact hCirclePeriodic 0)
  have hHEnd : ∀ θ, H (θ, 1) = pathMap (θ, θ) := fun θ =>
    hVWellDefined _ _ _ _ (by congr 1; push_cast; ring) rfl
  have hPeriodic : hasLiftWithMonodromy A (fun θ => pathMap (θ, θ)) g := by
    have h := (hAssembled.hLocalInput7 _ A g).2 H hHCont hHEndpoints
      (by rw [show (fun θ => H (θ, 0)) = x from funext hHStart]; exact hG)
    rwa [show (fun θ => H (θ, 1)) = fun θ => pathMap (θ, θ) from funext hHEnd] at h
  have hAuxOriginMem : pathMap (0, 0) ∈ Ω := by
    have hHZeroCont : Continuous fun t : ℝ => H (0, t) :=
      hHCont.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range hHZeroCont).subset_isClopen hR.1 ⟨x 0, ⟨0, hHStart 0⟩, hx0⟩
    rw [← hHEnd 0]
    exact hsub ⟨1, rfl⟩
  have hAutAux := hAssembled.hOrderData (SeparableCoeffs (d + n + 2)) (MulAut (Order.InvolutionGroup (d + n + 2))) Q.R'.K
    Q.R'.cocycle
  let thetaCurve : ℝ → SeparableCoeffs (d + n + 2) := fun θ => Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)
  have hCurveCont : Continuous thetaCurve :=
    hAllCont.comp (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have hCoeffPathPeriodic : Function.Periodic thetaCurve (2 * Real.pi) := fun θ =>
    congrArg Q.all (hVWellDefined _ _ _ _ (hExpEqOfPeriod _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (hAutAux.1 thetaCurve hCurveCont).1.exists
  have hy1 : ∀ θ : ℝ,
      (V (((θ + η : ℝ) : ℂ) * I) 0).1 = (V (((0 + η : ℝ) : ℂ) * I) 0).1.scale_transfer_props (exp (θ * I)) :=
    fun θ => by
      rw [hV, hV, ← (hAuxInst.2 _ _).2.1, ← exp_add]
      congr 2
      push_cast
      ring
  have hCurveInst := hCurveBase k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hZeroProp : isColorTwist (fun _ => 0) k g1 := by
    refine hAssembled.hCellInput (d + n + 2) Q.R' thetaCurve (fun _ => 0) (fun _ => 0) k g1 hCurveCont
      monotone_const (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : monicPolyOfCoeffs (markedPolynomialCoeff (d + n + 2) (V (((0 + η : ℝ) : ℂ) * I) 0).1) =
        ∏ i, (X - C (Q.R'.y (thetaCurve 0) i)) := by
      rw [← Q.all_eq]
      exact Q.R'.prod (thetaCurve 0)
    show monicPolyOfCoeffs (Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)).1 = _
    rw [Q.all_eq, hy1 θ, (hCurveInst.2 _).2.2 _ _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have hDerived := zero_column_rotation_eq_conj hZeroProp
  have hPowProp : IsRegularAlong Q.R'.K (fun θ => Q.all (pathMap (θ, 0))) (g1 ^ e) := (hAutAux.1 thetaCurve hCurveCont).2 g1 hCoeffPathPeriodic hg1 e
  have hAuxVerticalCont : Continuous fun θ : ℝ => pathMap (0, θ) :=
    hAuxXCont.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (hAutAux.1 (fun θ => Q.all (pathMap (0, θ))) (hAllCont.comp hAuxVerticalCont)).1.exists
  have hAuxVerticalFst : ∀ θ, (pathMap (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol⟩ := (hcols (pathMap (0, 0)) (by rw [hAuxVerticalFst]; exact hRegionMem 0)).1
  have hfix := hFixed34 (d + n + 2) Q.R' (fun θ => Q.all (pathMap (0, θ))) L a col g' hEstimate.1.1
    (hAllCont.comp hAuxVerticalCont) (fun θ => (hcols (pathMap (0, θ)) (by rw [hAuxVerticalFst]; exact hRegionMem θ)).1) hcol hg'
  have huniv : g' (subsetWord Finset.univ) = subsetWord Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have hHoloProp := hAutAux.2 (fun p => Q.all (pathMap p)) (g1 ^ e) g' (hAllCont.comp hAuxXCont)
    (fun p => congrArg Q.all (hVWellDefined _ _ _ _
      (hExpEqOfPeriod _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Q.all (hVWellDefined _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact hCirclePeriodic p.2))) hPowProp hg'
  obtain ⟨l, t, hw⟩ := hColExists 0 (pathMap (0, 0)) col (hAuxVerticalFst 0) hcol
  refine (hR.2 (fun θ => pathMap (θ, θ)) (g' * g1 ^ e) g
    (hAuxXCont.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) hAuxOriginMem hHoloProp.2 hPeriodic).2 _ e hw ?_
  have hY : g' ((subsetWord Finset.univ ^ k)⁻¹ ^ e) = (subsetWord Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (subsetWord Finset.univ ^ l * subsetWord {p | col p ≤ t}) =
      subsetWord Finset.univ ^ l * subsetWord {p | col p ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have hInvPowEq : (subsetWord (Finset.univ : Finset (Fin (d + n + 2))) ^ k)⁻¹ ^ e =
      (subsetWord Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, hDerived, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    hInvPowEq, inv_inv]

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
