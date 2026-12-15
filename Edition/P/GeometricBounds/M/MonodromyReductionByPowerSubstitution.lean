/- Reading edition
Combines power substitution on circles with rotation shifts and degeneration results to
constrain lift monodromy, using that identity monodromy forces zero shift.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.RootMonodromy

private lemma exists_pos_radius_of_eventually_ne_zero2 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma tendsto_rpow_inv_nat_nhds_gt_zero {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma circle_map_zero_pow (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma exists_scaled_circle_lift_pow {k d : ℕ} (Q : GaloisBasis k (d + 2)) (A : TowerConstants2 (Good k (d + 2)))
    (Ω : Set (Good k (d + 2))) (v : Fin k) (hR : Q.MonodromyControl A Ω v) (hScaling6 : ScaleActionProps) (hMonodromy4 : liftMonodromyProperties)
    (hCurveBound2 : localMapHomotopyInvariant) (y : ℂ → Good k (d + 2)) (N : ℕ) (e : ℤ) (u : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2))
    (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : WeightedPlaneAndMonicCoefficients.importedIsModel (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → Good k (d + 2), x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = WeightedPlaneAndMonicCoefficients.scale_transfer_props (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ hasLiftWithMonodromy A x (g ^ N) := by
  obtain ⟨hN, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, hDeltaEv⟩ := exists_pos_radius_of_eventually_ne_zero2 hH
  obtain ⟨ε, hε, hEpsEv⟩ := exists_pos_radius_of_eventually_ne_zero2 hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(tendsto_rpow_inv_nat_nhds_gt_zero hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hRadius13 hr₀ hrε γ hGammaPath hGammaMem14 g hg
  obtain ⟨radius, hRhoPos24, hRhoLt6⟩ := hRadius13
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have hRhoPow : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    hEpsEv _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have hContCircle : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have hSpec := (hMonodromy4 _ A g).1 _ hContCircle
  have hPeriodic := hSpec.2 hper (hSpec.1 γ hGammaPath hGammaMem14 hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [circle_map_zero_pow, hRhoPow]
  have hCirclePow : hasLiftWithMonodromy A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact hPeriodic
  have hDerivCircle := fun θ => hDeltaEv (circleMap 0 ρ θ) (circleMap_ne_center hRhoPos24.ne')
    (by rw [norm_circleMap_zero, abs_of_pos hRhoPos24]; exact hRhoLt6)
  have hGrowth62 : ∀ θ, (WeightedPlaneAndMonicCoefficients.scale_transfer_props (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).Good := fun θ =>
    (((hScaling6 k (d + 2)).2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hRhoPos24.ne'))).2.2.2
      (hDerivCircle θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have hIter := hCurveBound2 k d Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, hGrowth62 θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ hCirclePow
  · exact ⟨ρ, radius, _, hIter.1, fun θ => rfl, hIter.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((hDerivCircle w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((hDerivCircle w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := hDerivCircle θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [circle_map_zero_pow, hRhoPow, mul_zero, zero_add]
    exact (hyc 0).2

private lemma shift_eq_zero_of_identity_lift {k d : ℕ} {A : TowerConstants2 (Good k d)} {Ω : Set (Good k d)} {e : ℤ}
    {P : (ℝ → Good k d) → Prop} (hCusp : ∀ x g, x 0 ∈ Ω → P x → hasLiftWithMonodromy A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → Good k d} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : hasLiftWithMonodromy A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := hCusp x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem monodromy_of_power_substitution : PuiseuxMonodromyStep := by
  intro hScaling6 hMonodromy4 hLocal hCurveBound2 hStep hExtra k d Q A Ω v hR y N e u hy hM hcusp
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have hCusp := hStep k d Q A Ω v hR u e hu hcusp
  have hBoundY := @exists_scaled_circle_lift_pow k d Q A Ω v hR hScaling6 hMonodromy4 hCurveBound2 y N e u hy hM
  have hZeroPow : ∀ s, WeightedPlaneAndMonicCoefficients.scale_transfer_props (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((hScaling6 k (d + 2)).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hBoundY hCusp] with r hr γ hGammaPath hGammaMem14 g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ hGammaPath hGammaMem14 g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).MatchedGenerated
    · obtain ⟨O, hO, hOSpec⟩ := hLocal k d Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, hBallSub⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ hRhoPos24 hRhoLt6 θ
        have hRhoPos : 0 < ρ := hRhoPos24
        apply hBallSub
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hRhoPos]
        exact hRhoLt6
      filter_upwards [hBoundY (hCusp.and hS)] with r hr γ hGammaPath hGammaMem14 g hg
      obtain ⟨ρ, ⟨hRhoPos25, hRhoBound2⟩, x, hx₀, hx, hl⟩ := hr γ hGammaPath hGammaMem14 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).MatchedGenerated
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨shift_eq_zero_of_identity_lift hRhoPos25 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (hOSpec x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, hZeroPow]
        exact hRhoBound2 θ
    · have hGrowth62 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Good := by
        obtain ⟨-, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [hBoundY (hCusp.and (hExtra k d Q A Ω v hR u hu hn hGrowth62))]
        with r hr γ hGammaPath hGammaMem14 g hg
      obtain ⟨ρ, ⟨hRhoPos25, hRhoBound⟩, x, hx₀, hx, hl⟩ := hr γ hGammaPath hGammaMem14 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).MatchedGenerated
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := shift_eq_zero_of_identity_lift hRhoPos25 hx₀ hx hl
      exact hRhoBound x 1 hx₀ (fun θ => by rw [hx θ, hZeroPow]) hl rfl

end ArithmeticCore.MilnorWood2.RootMonodromy
