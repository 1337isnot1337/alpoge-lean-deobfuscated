/- Reading edition
Factors out a common integer power from a meromorphic configuration and tracks a
separating direction to identify the monodromy shift as the negative logarithmic growth
coefficient.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

private lemma exists_meromorphic_leading_config {m : ℕ} {Y : ℂ → ComplexVec (m + 2)} (hMero2 : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → ComplexVec (m + 2)) (w : ComplexVec (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, hOrd⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord hValEq using hex
    exact ⟨ord, hValEq⟩
  have hNonzero : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, hj0Mem, hj0Min⟩ := Finset.exists_mem_eq_inf' hNonzero ord
  have hOrdMin : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    hj0Min ▸ Finset.inf'_le _ (by simp [hi])
  have hjZeroNe : j₀ ≠ 0 := (Finset.mem_erase.mp hj0Mem).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (hjZeroNe h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, hYEq⟩ := (meromorphicOrderAt_eq_int_iff (hMero2 i)).mp (hOrd i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (hOrdMin i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hYEq, self_mem_nhdsWithin] with s hs hs0
        have hsNe13 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hsNe13, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma log_growth_eq_leading_exponent {m : ℕ} {Y V : ℂ → ComplexVec m} {w : ComplexVec m} {n : ℤ} {a : ℝ}
    (hValuationAux10 : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : HasLogGrowth Y (fun y => Real.log (normSq2 y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : ComplexVec m => normSq2 v) := by
    unfold normSq2
    fun_prop
  have hpos : 0 < normSq2 w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold normSq2
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => normSq2 (V s)) (𝓝[≠] 0) (𝓝 (normSq2 w)) := (hcont.tendsto w).comp hV
  have hLogTendsto : Tendsto (fun s => Real.log (normSq2 (V s))) (𝓝[≠] 0) (𝓝 (Real.log (normSq2 w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < normSq2 (V s) ∧
      |Real.log (normSq2 (V s))| ≤ |Real.log (normSq2 w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [hLogTendsto.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (normSq2 (V s))) (Real.log (normSq2 w))]
  have hLogEq : ∀ s ≠ (0 : ℂ), 0 < normSq2 (V s) → Real.log (normSq2 (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (normSq2 (V s)) := by
    intro s hs hVs
    have hNormSqEq : normSq2 (Y s) = (‖s‖ ^ n) ^ 2 * normSq2 (V s) := by
      unfold normSq2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hValuationAux10 s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [hNormSqEq, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra hNonzero
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hNonzero))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (normSq2 w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨hYs, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have hsNe13 : s ≠ 0 := hs0
  have hcs' : |Real.log (normSq2 (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [hLogEq s hsNe13 hYs] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (normSq2 w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (normSq2 w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma exists_stable_separating_direction {m : ℕ} {w : ComplexVec m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, IsSeparatedByAngle S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have hNonzero : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' hNonzero h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have hRe := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at hRe
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' hNonzero h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have hhj : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have hEventually : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have hhk : h k = μ := (Finset.mem_filter.mp hk).2
          have hhl : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm hhl)
            simp only [h] at hhk this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : ComplexVec m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v hv _ _ => hv
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (hEventually k)] with v hv
    exact fun k hk l hl => hv k l hk hl

private lemma separation_mul_circleMap_zpow {m : ℕ} {S : Finset (Fin m)} {v : ComplexVec m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : IsSeparatedByAngle S v φ) : IsSeparatedByAngle S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma shift_by_integer_turns {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma endpoint_eq_of_locally_constant {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem meromorphic_monodromy_shift : MeromorphicMonodromyShift := by
  intro d A Y a hMero2 hinj hValEq
  obtain ⟨n, V, w, hValuationAux10, hV, i₀, j₀, hij⟩ := exists_meromorphic_leading_config hMero2 hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := log_growth_eq_leading_exponent hValuationAux10 hV hw0 hValEq
  obtain ⟨S, φ, hS, hPhiProp, hSpec⟩ := exists_stable_separating_direction ⟨i₀, j₀, hij⟩
  obtain ⟨b, hbMem7, hbSpec11, hbFine⟩ := A.fix S hS hPhiProp
  have hEventuallyInj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ IsSeparatedByAngle S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually hSpec)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEventuallyInj)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ hNodeMem g hg
  have hCircle : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      IsSeparatedByAngle S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have hDistLt : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball hDistLt hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (hValuationAux10 _ hs0)
    rw [hNodeMem θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact separation_mul_circleMap_zpow n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hWind := endpoint_eq_of_locally_constant b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => hbMem7 _ (hCircle θ hθ).1 (hCircle θ hθ).2)
  simp only [mul_zero, add_zero, hg, hbSpec11] at hWind
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have hLift := shift_by_integer_turns A.c b hbFine (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at hWind
  rw [hWind, hLift, ha]
  ring

end ArithmeticCore.MilnorWood2.Order
