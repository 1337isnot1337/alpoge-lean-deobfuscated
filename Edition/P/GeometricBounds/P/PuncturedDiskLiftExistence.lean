/- Reading edition
Proves that a map continuous on a punctured disk admits a lift continuous there under the
principal covering and trivial monodromy hypotheses.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

open Set Filter Topology Metric Complex

namespace ArithmeticCore.MilnorWood2.OrderedLevels

theorem lift_of_trivial_monodromy : TrivialMonodromyPunctureLift := by
  intro X Z G _ _ _ _ p σ r hP hσ hC
  choose pre hpre using fun x : X => hP.surj x (mem_univ x)
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun s => pre (σ s), ?_, fun s => hpre _⟩
    rw [ball_eq_empty.mpr hr, empty_sdiff]
    exact continuousOn_empty _
  set H : Set ℂ := {w | w.re < Real.log r} with hH
  have hHOpen : IsOpen H := isOpen_lt continuous_re continuous_const
  have hExpMemPuncturedBall : ∀ w ∈ H, exp w ∈ ball (0 : ℂ) r \ {0} := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hw
      _ = r := Real.exp_log hr
  have hPuncturedNeZero : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ≠ 0 := fun s hs => by simpa using hs.2
  have hLogMemH : ∀ s ∈ ball (0 : ℂ) r \ {0}, log s ∈ H := by
    intro s hs
    have h := hs.1
    rw [mem_ball_zero_iff] at h
    show (log s).re < Real.log r
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (hPuncturedNeZero s hs)) h
  have hmem : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by simp [hH]
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log r)).contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace H := hHOpen.locallyPathConnectedSpace
  have hCoveringMap : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  let f : C(H, X) := ⟨fun w => σ (exp w),
    hσ.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => hExpMemPuncturedBall w w.2⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hCoveringMap.existsUnique_continuousMap_lifts f ⟨_, hmem⟩ (pre _) (hpre _)
  have hLiftEq : ∀ w : H, p (F w) = σ (exp w) := fun w => congr_fun hF w
  have hT : ∀ w ∈ H, w + 2 * Real.pi * I ∈ H := fun w hw => by simpa [hH] using hw
  let T : H → H := fun w => ⟨w + 2 * Real.pi * I, hT w w.2⟩
  have hTContinuous : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have hLiftTranslateEq : ∀ w : H, p (F (T w)) = p (F w) := fun w => by
    rw [hLiftEq, hLiftEq]
    exact congrArg σ (exp_periodic w.1)
  obtain ⟨g, hg, -⟩ := hP.trans (F ⟨_, hmem⟩) (F (T ⟨_, hmem⟩)) (mem_univ _) (hLiftTranslateEq _)
  have hshift : ∀ w, F (T w) = g • F w := by
    have := hCoveringMap.eq_of_comp_eq (F.continuous.comp hTContinuous) ((hP.cont g).comp F.continuous)
      (funext fun w => by simp only [Function.comp_apply, hP.inv, hLiftTranslateEq]) ⟨_, hmem⟩ hg.symm
    exact fun w => congr_fun this w
  obtain ⟨ρ, hRhoSpec, hRhoPos, hρr⟩ := (hC.and (Ioo_mem_nhdsGT hr)).exists
  have hMemH3 : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ H := fun θ => by
    simpa [hH] using Real.log_lt_log hRhoPos hρr
  let γ : ℝ → Z := fun θ => F ⟨_, hMemH3 θ⟩
  have hGammaContinuous : Continuous γ :=
    F.continuous.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).subtype_mk _)
  have hg1 : g = 1 := by
    refine hRhoSpec γ hGammaContinuous.continuousOn (fun θ _ => ?_) g ?_
    · show p (F _) = _
      rw [hLiftEq]
      congr 1
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log hRhoPos, zero_add]
    · have : (⟨_, hMemH3 (2 * Real.pi)⟩ : H) = T ⟨_, hMemH3 0⟩ := Subtype.ext (by
        simp only [T]
        push_cast
        ring)
      show F _ = g • F _
      rw [this, hshift]
  classical
  let extendedLift : ℂ → Z := fun w => if h : w ∈ H then F ⟨w, h⟩ else pre (σ 0)
  have hLiftFEq : ∀ w (h : w ∈ H), extendedLift w = F ⟨w, h⟩ := fun w h => dite_eq_left h
  have hLiftPeriodic : Function.Periodic extendedLift (2 * Real.pi * I) := by
    intro w
    by_cases h : w ∈ H
    · rw [hLiftFEq w h, hLiftFEq _ (hT w h)]
      have := hshift ⟨w, h⟩
      rwa [hg1, one_smul] at this
    · have h' : w + 2 * Real.pi * I ∉ H := by simpa [hH] using h
      simp only [extendedLift, dite_eq_right h, dite_eq_right h']
  have hLiftFCont : ContinuousOn extendedLift H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    exact hLiftFEq w w.2
  let τ : ℂ → Z := fun s => if s ∈ ball (0 : ℂ) r \ {0} then extendedLift (log s) else pre (σ s)
  have hτ : ∀ s ∈ ball (0 : ℂ) r \ {0}, τ s = extendedLift (log s) := fun s hs => ite_eq_left hs
  have hTauExp : ∀ w ∈ H, τ (exp w) = extendedLift w := by
    intro w hw
    rw [hτ _ (hExpMemPuncturedBall w hw)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    rw [hn, hLiftPeriodic.int_mul n w]
  refine ⟨τ, ?_, fun s => ?_⟩
  · have hD : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    rw [continuousOn_open_iff hD]
    intro t ht
    have : ball (0 : ℂ) r \ {0} ∩ τ ⁻¹' t = exp '' (H ∩ extendedLift ⁻¹' t) := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        refine ⟨log s, ⟨hLogMemH s hs, ?_⟩, exp_log (hPuncturedNeZero s hs)⟩
        show extendedLift (log s) ∈ t
        rw [← hτ s hs]
        exact hst
      · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
        refine ⟨hExpMemPuncturedBall w hw, ?_⟩
        show τ (exp w) ∈ t
        rw [hTauExp w hw]
        exact hwt
    rw [this]
    exact isOpenMap_exp _ ((continuousOn_open_iff hHOpen).mp hLiftFCont t ht)
  · by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · rw [hτ s hs, hLiftFEq _ (hLogMemH s hs), hLiftEq]
      exact congrArg σ (exp_log (hPuncturedNeZero s hs))
    · simp only [τ, ite_eq_right hs, hpre]

end ArithmeticCore.MilnorWood2.OrderedLevels
