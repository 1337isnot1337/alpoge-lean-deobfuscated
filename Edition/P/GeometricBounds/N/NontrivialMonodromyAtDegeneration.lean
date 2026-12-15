/- Reading edition
Combines Puiseux parametrization, circle monodromy and column decomposition to exclude
lifts with identity monodromy around sufficiently small circles at a degeneration.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open Monodromy

variable {k d : ℕ}

private theorem eventually_circle_of_nhds {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem mem_of_isClopen_continuous {X : Type} [TopologicalSpace X] {Ω : Set X} (hClopen : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (hClopen.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem eq_of_mem_Ioo_strictMono2 {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem exists_eq_of_prod_eq {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have hRoot5 : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at hRoot5
  obtain ⟨i, -, hi⟩ := hRoot5
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private theorem continuous_of_circleMap {u : ℂ → WeightedPlaneAndMonicCoefficients k d} {r : ℝ} {x : ℝ → Good k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodic_of_circleMap {u : ℂ → WeightedPlaneAndMonicCoefficients k d} {r : ℝ} {x : ℝ → Good k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem no_identity_lift_of_split_data (monodromy_package_assembled : MonodromyConclusions) (hOrderData : transportMonodromyProperties) (puiseux_root_parametrization : puiseuxRootParametrization)
    (nested : circleMonodromyFactorization) (hLocalInput7 : liftMonodromyProperties) (hCellReduction : columnDecompositionProperty) (Q : GaloisBasis k (d + 2))
    (A : TowerConstants2 (Good k (d + 2))) (Ω : Set (Good k (d + 2))) (v : Fin k) (hQ : Q.MonodromyControl A Ω v)
    (u : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2)) (hu : AnalyticAt ℂ u 0) (hn : ¬(u 0).MatchedGenerated)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Good) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hData30 : IsExceptionalStripPartition (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → Good k (d + 2), x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬hasLiftWithMonodromy A x 1 := by
  classical
  obtain ⟨N, y, hN, hy, hRootParam⟩ := puiseux_root_parametrization (d + 2) (fun s => (u s).2) (analyticAt_snd.comp hu)
    (hg.mono fun s hs => hs.2)
  have hMonicSplit : monicPolyOfCoeffs (u 0).2 = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using hRootParam.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => hData30.2.2 (y 0 i) (Or.inr (by
    rw [hMonicSplit, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)))
  choose τ hReal5 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    eq_of_mem_Ioo_strictMono2 hData30.1 (hData30.2.1 t ht) (h ▸ hData30.2.1 t' ht')
  have hPowTendsto : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [hPowTendsto.eventually hg, nhdsWithin_le_nhds hRootParam] with s hs hps
    have h := hs.2
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hReInj : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (hReal5 i) _ (hReal5 j) h]
  obtain ⟨ω, hω⟩ := nested (d + 2) Q.R y hy hinj hReInj
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact hData30.2.1 _ (hReal5 i)))
  obtain ⟨cellData, O, hO, hLocalEstimate⟩ := hCellReduction k d Q (u 0) L a β hData30
  have hEventuallyIn : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O ∧ ContinuousAt u s :=
    (hu.continuousAt.eventually_mem hO).and (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have hRoot5 : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [hRoot5.eventually (hω.and (eventually_circle_of_nhds (hRootParam.and hcol))),
    eventually_circle_of_nhds hEventuallyIn, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx hEq88
  obtain ⟨hRhoLower, hRhoUpper⟩ := hρ
  have hRootPow : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := continuous_of_circleMap hx fun θ => (hr θ).2
  have hxp := periodic_of_circleMap hx
  have hPathProp : hasLiftWithMonodromy A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((hLocalInput7 _ A 1).1 x hxc).2 hxp hEq88 (N * ω) (N * k.factorial)
  have hPathCont : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have hClopenMem := mem_of_isClopen_continuous hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have hGadgetCont : Continuous fun θ => (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).degreeSteps :=
    continuous_induced_rng.2 ((continuous_snd.comp continuous_subtype_val).comp hPathCont)
  obtain ⟨φ, hφ, -⟩ := ((hOrderData _ _ Q.R.K Q.R.cocycle).1 _ hGadgetCont).1
  have hfix := ((hQ.2 _ φ 1 hPathCont hClopenMem hφ hPathProp).1).1 rfl
  have hMonicEq : ∀ θ : ℝ, monicPolyOfCoeffs (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).degreeSteps.1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (hRhoUpper (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, hRootPow] at h
    change monicPolyOfCoeffs (x _).1.2 = _
    rw [hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, hColProp, hl, hMatch⟩ := hRhoLower k.factorial _ φ hMonicEq hφ
  have hclosed := monodromy_package_assembled.twist d (Fin k) _ k.factorial col ψ l (Q.edges _).1.1 (Nat.factorial_pos k)
    (by simp) hmono hColProp hl (hφψ ▸ hfix)
  obtain ⟨colLabel, hLocalWitness, hCount⟩ := hLocalEstimate (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)) (by rw [hx]; exact (hr _).1)
  have hRootMatch : ∀ p, ∃ i, Q.R.y (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).degreeSteps p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ colLabel p = τ i := fun p => by
    obtain ⟨i, hi⟩ := exists_eq_of_prod_eq ((Q.R.prod _).symm.trans (hMonicEq 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, eq_of_mem_Ioo_strictMono2 hData30.1 ((hLocalWitness.2 p).2) ?_⟩
    rw [hi]
    exact (hRhoUpper ω).2 i
  have hColIff : ∀ p q, col p = col q ↔ colLabel p = colLabel q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hRootMatch p
    obtain ⟨j, hj, hqRoot⟩ := hRootMatch q
    rw [hMatch p q i j hi hj, hpi, hqRoot, hτ i, hτ j]
    exact ⟨fun h => hβ _ (hReal5 i) _ (hReal5 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hnormal : ∀ t < L, (u 0).HasTotalMultiplicity (β t) := fun t ht => by
    refine (hCount t ht).2.2.2 fun w => ?_
    by_cases hp : ∃ p, colLabel p = t
    · obtain ⟨p, rfl⟩ := hp
      have hFilterEq : (Finset.univ.filter fun i => colLabel i = colLabel p) = colorClass col p := by
        ext j
        simp [colorClass, hColIff]
      rw [hFilterEq]
      exact hclosed p w
    · push Not at hp
      have hempty : (Finset.univ.filter fun i => colLabel i = t) = ∅ := by
        ext j
        simp [hp j]
      rw [hempty]
      refine ⟨1, one_pos, ?_⟩
      have h1 : ArithmeticCore.MilnorWood2.Order.subsetWord (∅ : Finset (Fin (d + 2))) = 1 := by
        simp [ArithmeticCore.MilnorWood2.Order.subsetWord, ArithmeticCore.MilnorWood2.Order.wordProduct2]
      rw [h1, one_pow]
      exact (monodromy_package_assembled.walkTrace d (Fin k) _ w).2.2.1
  apply hn
  intro T
  by_cases hT : ∃ t < L, T = β t
  · obtain ⟨t, ht, rfl⟩ := hT
    exact hnormal t ht
  · push Not at hT
    exact cellData T hT

theorem degeneration_monodromy_nontrivial : DegenerationNontrivialStep := by
  intro monodromy_package_assembled hOrderData puiseux_root_parametrization nested hSpecAux hLocalInput7 hRootAux hCellReduction k d Q A Ω v hQ u hu hn hg
  obtain ⟨η, L, a, β, hData30⟩ := hRootAux k (d + 2) (u 0) Q.pos
  have hS := hSpecAux k (d + 2)
  have hScaleInvariant : ∀ (κ : ℂ) (w : WeightedPlaneAndMonicCoefficients k (d + 2)), κ ≠ 0 → ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ w).Good ↔ w.Good) := fun κ w hκ =>
    ((hS.2 w κ).2.2.2.1 hκ).2.2
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hAnalytic : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => WeightedPlaneAndMonicCoefficients.scale_transfer_props (Complex.exp (η * Complex.I)) (u s)) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) hAnalytic
  have hn' : ¬(WeightedPlaneAndMonicCoefficients.scale_transfer_props (Complex.exp (η * Complex.I)) (u 0)).MatchedGenerated := fun h =>
    hn ((((hS.2 (u 0) _).2.2.2.1 hκ).2.1).1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (WeightedPlaneAndMonicCoefficients.scale_transfer_props (Complex.exp (η * Complex.I)) (u s)).Good :=
    hg.mono fun s hs => (hScaleInvariant _ _ hκ).2 hs
  have hA := no_identity_lift_of_split_data monodromy_package_assembled hOrderData puiseux_root_parametrization nested hLocalInput7 hCellReduction Q A Ω v hQ _ hu' hn' hg'
    hData30
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_circle_of_nhds hE] with r hr hc x g hx0 hx hEq88 hg1
  subst hg1
  have hxc := continuous_of_circleMap hx hc
  let H : ℝ × ℝ → Good k (d + 2) := fun p =>
    ⟨WeightedPlaneAndMonicCoefficients.scale_transfer_props (Complex.exp ((p.2 * η : ℝ) * Complex.I)) (x p.1).1,
      (hScaleInvariant _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have hHCont : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have hHPeriodic : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodic_of_circleMap hx 0
    rw [zero_add] at h
    simp only [H, h]
  have hHBase : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have hLocalResult := (hLocalInput7 _ A 1).2 H hHCont hHPeriodic (hHBase ▸ hEq88)
  have hHEndMem : H (0, 1) ∈ Ω := mem_of_isClopen_continuous hQ.1 (f := fun t => H (0, t))
    (hHCont.comp (by fun_prop)) (a := 0) (by simpa only [hHBase] using congrFun hHBase 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) hHEndMem (fun θ => by simp [H, hx]) hLocalResult

end ArithmeticCore.MilnorWood2.RootMonodromy
