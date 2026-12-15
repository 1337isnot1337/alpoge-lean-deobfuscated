/- Reading edition
Proves a continuity removal lemma for three excluded points and constructs a holomorphic
extension to Re(w) > 1 - δ of ∑_p a(p) log(p) p^(-w) - α/(w - 1) from exponentially
integrable smoothed deviations.
-/

module

public import P.ZeroEstimates.I.IntegratedAndSmoothedDeviationProperties
public import P.ZeroEstimates.L.LaplaceTransformHalfPlaneDerivatives

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem eq_of_eq_off_one_two_three {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have hEventuallyNe : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have hEventuallyEq : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), hEventuallyNe 1, hEventuallyNe 2,
      hEventuallyNe 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hEventuallyEq.symm)

theorem exists_holomorphic_ext_primeSeries {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |smoothedDeviation a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_integratedDeviation ha ha' hα hα'
  set D := integratedDeviation a α with hD
  set S := smoothedDeviation a α with hS
  have hSDef : S = expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D := rfl
  have hWeightsPos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := lipschitz_on_exp_kernel_sum (a := ![12, -24, 12]) hWeightsPos hL
  rw [← hSDef] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := LaplaceTheory.laplaceTransform (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have hRemainderIntegrable : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have hRDiffOn : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := LaplaceTheory.differentiableOn_laplace_transform hRemainderIntegrable
  set laplaceD : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with hLocalAux2
  have hIntegrable12 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := CompletedL.integrableOn_lipschitz_mul_cexp (CompletedL.lipschitz_max_zero_extension hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have hDiffOn : DifferentiableOn ℂ laplaceD {s : ℂ | 0 < s.re} := LaplaceTheory.differentiableOn_laplace_transform hIntegrable12
  have hLaplaceSEq : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      LaplaceTheory.integrableOn_laplace_of_re hRemainderIntegrable (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have hLaplaceAway : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      laplaceD s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * laplaceD 1 * ((2 - s) * (3 - s)) - 24 * laplaceD 2 * ((1 - s) * (3 - s)) +
          12 * laplaceD 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have hTransformFormula := laplace_exp_kernel_sum (a := ![12, -24, 12]) hWeightsPos hL hs hsr
    rw [← hSDef, hLaplaceSEq s hs] at hTransformFormula
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at hTransformFormula
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = laplaceD 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = laplaceD 2 := rfl
    have hLaplaceDThree : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = laplaceD 3 := rfl
    have hLaplaceDS : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = laplaceD s := rfl
    rw [e1, e2, hLaplaceDThree, hLaplaceDS] at hTransformFormula
    have hOneSubSNeZero : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have hThreeSubSNeZero : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [hTransformFormula]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * laplaceD 1 * ((2 - s) * (3 - s)) - 24 * laplaceD 2 * ((1 - s) * (3 - s)) +
      12 * laplaceD 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have hLaplaceDEqG : ∀ s : ℂ, 0 < s.re → laplaceD s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have hDiffAt6 : DifferentiableAt ℂ R s₀ :=
      hRDiffOn.differentiableAt ((LaplaceTheory.isOpen_right_half_plane2 (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have hDiffAt2 : DifferentiableAt ℂ laplaceD s₀ :=
      hDiffOn.differentiableAt ((LaplaceTheory.isOpen_right_half_plane2 0).mem_nhds hs₀)
    refine eq_of_eq_off_one_two_three (LaplaceTheory.isOpen_right_half_plane2 0) hs₀ hDiffAt2.continuousAt
      ?_ (fun s hs h1 h2 h3 => hLaplaceAway s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add hDiffAt6.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * laplaceD 1 * ((2 - s) * (3 - s)) - 24 * laplaceD 2 * ((1 - s) * (3 - s)) +
      12 * laplaceD 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have hVDiffOn : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have hDiffAt6 : DifferentiableAt ℂ R s := hRDiffOn.differentiableAt ((LaplaceTheory.isOpen_right_half_plane2 (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have hMulEq4 : ∀ s : ℂ, 0 < s.re → s * laplaceD s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [hLaplaceDEqG s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have hDiffAtV : DifferentiableAt ℂ V (w - 1) :=
      hVDiffOn.differentiableAt ((LaplaceTheory.isOpen_right_half_plane2 (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      hDiffAtV.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := laplace_integratedDeviation ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have hLaplaceDShift : laplaceD (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := hMulEq4 (w - 1) hs
    rw [hLaplaceDShift] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end ZeroEstimates
