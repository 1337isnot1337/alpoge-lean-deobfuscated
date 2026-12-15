/- Reading edition
Combines rotated cuts, nearby column properties and the column closure criterion to rule
out trivial monodromy around sufficiently small circles in the specified degenerations.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open Monodromy RootMonodromy Complex
open WordMonodromy (StepConclusions)

private theorem eventually_forall_circleMap {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem mem_clopen_along_continuous_path {X : Type} [TopologicalSpace X] {Ω : Set X} (hClopen : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (hClopen.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem eq_of_mem_strictMono_intervals {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem exists_eq_of_linear_products_eq {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have hRoot5 : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at hRoot5
  obtain ⟨i, -, hi⟩ := hRoot5
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

variable {k d n : ℕ}

private theorem continuous_circle_subtype_lift {u : ℂ → MarkedPlanePresentation k d n} {r : ℝ} {x : ℝ → AdmissibleParameters2 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodic_circle_subtype_lift {u : ℂ → MarkedPlanePresentation k d n} {r : ℝ} {x : ℝ → AdmissibleParameters2 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem nontrivial_monodromy_of_marked_cut (cell_decomposition_inputs_assembled : CellDecompositionInputs) (word_monodromy_properties : StepConclusions) (hCurveBase : CombinedPolynomialProperties)
    (hBaseStep4 : MarkedBranchTransportProperties) (hCurveData3 : NearbyMarkedColumnProperties) (hDataConclusion : ColumnClosureCriterion) (Q : MarkedBranchData k d n)
    (A : TowerConstants2 (AdmissibleParameters2 k (d + 2) n)) (Ω : Set (AdmissibleParameters2 k (d + 2) n)) (v : Fin k) (hQ : Q.MonodromyControl A Ω v)
    (u : ℂ → MarkedPlanePresentation k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).ImportedGeneralCase) (hn : ¬(u 0).MatchedGenerated)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Good) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hEstimate : SplitDataWithMarkedPoints (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → AdmissibleParameters2 k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬hasLiftWithMonodromy A x 1 := by
  classical
  have hCurveInst := hCurveBase k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => markedPolynomialCoeff (d + n + 2) (u s)) 0 := (hCurveInst.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, hAssembledProp⟩ := cell_decomposition_inputs_assembled.puiseux_root_parametrization (d + n + 2) (fun s => markedPolynomialCoeff (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (hCurveInst.2 (u s)).2.1 hs)
  have hMonicFactor : monicPolyOfCoeffs (markedPolynomialCoeff (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using hAssembledProp.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have hRoot5 : (monicPolyOfCoeffs (markedPolynomialCoeff (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [hMonicFactor, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(hCurveInst.2 (u 0)).1, eval_mul, mul_eq_zero] at hRoot5
    rcases hRoot5 with h | h
    · exact hEstimate.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, hEstimateAt⟩ := hEstimate.2 p
      refine ⟨t, ht, ?_⟩
      rw [← hEstimateAt]
      simpa [sub_eq_zero] using hp
  choose τ hReal4 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    eq_of_mem_strictMono_intervals hEstimate.1.1 (hEstimate.1.2.1 t ht) (h ▸ hEstimate.1.2.1 t' ht')
  have hPowTendsto : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [hPowTendsto.eventually hg, nhdsWithin_le_nhds hAssembledProp] with s hs hps
    have h := (hCurveInst.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hReInj : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (hReal4 i) _ (hReal4 j) h]
  obtain ⟨ω, hω⟩ := cell_decomposition_inputs_assembled.nested (d + n + 2) Q.R' y hy hinj hReInj
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact hEstimate.1.2.1 _ (hReal4 i)))
  obtain ⟨O, hO, hOData⟩ := hCurveData3 k d n Q (u 0) L a β hEstimate
  obtain ⟨O', hOpenOAux, hNN⟩ := hDataConclusion k d n Q (u 0) L a β hEstimate
  have hEventuallyMem : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem hOpenOAux)).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have hRoot5 : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [hRoot5.eventually (hω.and (eventually_forall_circleMap (hAssembledProp.and hcol))),
    eventually_forall_circleMap hEventuallyMem, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx hEq75
  obtain ⟨hRhoLower, hRhoUpper⟩ := hρ
  have hRootPow : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := continuous_circle_subtype_lift hx fun θ => (hr θ).2
  have hxp := periodic_circle_subtype_lift hx
  have hPathProp : hasLiftWithMonodromy A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((cell_decomposition_inputs_assembled.hLocalInput7 _ A 1).1 x hxc).2 hxp hEq75 (N * ω) (N * k.factorial)
  have hPathCont : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have hClopenMem := mem_clopen_along_continuous_path hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have hAllCont : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (hBaseStep4 k d n Q).1.comp hPathCont
  obtain ⟨φ, hφ, -⟩ := ((cell_decomposition_inputs_assembled.hOrderData _ _ Q.R'.K Q.R'.cocycle).1 _ hAllCont).1
  have hfix := ((hQ.2 _ φ 1 hPathCont hClopenMem hφ hPathProp).1).1 rfl
  have hMonicEq : ∀ θ : ℝ, monicPolyOfCoeffs (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (hRhoUpper (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, hRootPow] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, hColProp, hl, hMatch⟩ := hRhoLower k.factorial _ φ hMonicEq hφ
  have hclosed := word_monodromy_properties.cm_class_number (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono hColProp
    hl (hφψ ▸ hfix)
  have hStartMem : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨rootLabel, hRootLabel⟩ := (hOData _ hStartMem.1).1
  have hRootIndex : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ rootLabel p = τ i := fun p => by
    obtain ⟨i, hi⟩ := exists_eq_of_linear_products_eq ((Q.R'.prod _).symm.trans (hMonicEq 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, eq_of_mem_strictMono_intervals hEstimate.1.1 ((hRootLabel.2 p).2) ?_⟩
    rw [hi]
    exact (hRhoUpper ω).2 i
  have hColIff : ∀ p q, col p = col q ↔ rootLabel p = rootLabel q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hRootIndex p
    obtain ⟨j, hj, hqRoot⟩ := hRootIndex q
    rw [hMatch p q i j hi hj, hpi, hqRoot, hτ i, hτ j]
    exact ⟨fun h => hβ _ (hReal4 i) _ (hReal4 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hGlueEq : ∀ p, colorClass rootLabel p = colorClass col p := fun p => by
    ext j
    simp [colorClass, hColIff]
  exact hn ((hNN _ hStartMem.2 rootLabel hRootLabel).2 hgen fun p w => hGlueEq p ▸ hclosed p w)

theorem degeneration_nontrivial_monodromy : DegenerationMonodromyStep := by
  intro cell_decomposition_inputs_assembled word_monodromy_properties hCurveBase hCurveAux hBaseStep4 hStepAux hCurveData3 hDataConclusion k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, hEstimate⟩ := hStepAux k (d + 2) n (u 0) Q.pos
  have hS := hCurveAux k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hScaleGrowth : ∀ (κ : ℂ) (w : MarkedPlanePresentation k (d + 2) n), κ ≠ 0 → ((w.scale_transfer_props κ).Good ↔ w.Good) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have hAnalytic : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).scale_transfer_props (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) hAnalytic
  have hScaledProp : ((u 0).scale_transfer_props (Complex.exp (η * Complex.I))).ImportedGeneralCase := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).scale_transfer_props (Complex.exp (η * Complex.I))).MatchedGenerated := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).scale_transfer_props (Complex.exp (η * Complex.I))).Good :=
    hg.mono fun s hs => (hScaleGrowth _ _ hκ).2 hs
  have hA := nontrivial_monodromy_of_marked_cut cell_decomposition_inputs_assembled word_monodromy_properties hCurveBase hBaseStep4 hCurveData3 hDataConclusion Q A Ω v hQ _ hu' hScaledProp hn'
    hg' hEstimate
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_forall_circleMap hE] with r hr hc x g hx0 hx hEq75 hg1
  subst hg1
  have hxc := continuous_circle_subtype_lift hx hc
  let H : ℝ × ℝ → AdmissibleParameters2 k (d + 2) n := fun p =>
    ⟨(x p.1).1.scale_transfer_props (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (hScaleGrowth _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have hHCont : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have hHPeriodic : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodic_circle_subtype_lift hx 0
    rw [zero_add] at h
    simp only [H, h]
  have hHBase : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have hHomotopy := (cell_decomposition_inputs_assembled.hLocalInput7 _ A 1).2 H hHCont hHPeriodic (hHBase ▸ hEq75)
  have hHEndMem : H (0, 1) ∈ Ω := mem_clopen_along_continuous_path hQ.1 (f := fun t => H (0, t))
    (hHCont.comp (by fun_prop)) (a := 0) (by simpa only [hHBase] using congrFun hHBase 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) hHEndMem (fun θ => by simp [H, hx]) hHomotopy

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
