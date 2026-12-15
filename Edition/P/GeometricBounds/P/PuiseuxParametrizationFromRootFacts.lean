/- Reading edition
Derives the Puiseux root parametrization from monic polynomial root properties, using a
coefficient bound on the norms of complex roots.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.C.ContinuousPolynomialRootSelection
import P.GeometricBounds.S.SimplePolynomialRootDifferentiability

noncomputable section

open Set Filter Topology Metric Polynomial Complex
open scoped Real

namespace ArithmeticCore.MilnorWood2.RootMonodromy

private lemma norm_root_le_one_add_sum_coeff_norms {d : ℕ} {c y : Fin d → ℂ} (h : monicPolyOfCoeffs c = ∏ i, (X - C (y i)))
    (i : Fin d) : ‖y i‖ ≤ 1 + ∑ j, ‖c j‖ := by
  have hRootEq : (y i) ^ d + ∑ j : Fin d, c j * (y i) ^ (j : ℕ) = 0 := by
    have := congrArg (eval (y i)) h
    simp only [monicPolyOfCoeffs, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      eval_prod, eval_sub] at this
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hsum : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hy : ‖y i‖ ≤ 1
  · linarith
  push Not at hy
  have hd : 0 < d := Fin.pos i
  have hNormPowLe : ‖y i‖ ^ d ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    have e : (y i) ^ d = -∑ j : Fin d, c j * (y i) ^ (j : ℕ) := eq_neg_of_add_eq_zero_left hRootEq
    rw [← norm_pow, e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hy.le
    · omega
  have hpos : 0 < ‖y i‖ ^ (d - 1) := by positivity
  have : ‖y i‖ * ‖y i‖ ^ (d - 1) ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hd]
  linarith [le_of_mul_le_mul_right this hpos]

theorem puiseux_of_monic_root_facts : PuiseuxStep := by
  intro hRatio d b hb hsep
  obtain ⟨-, -, ⟨v, hv, hProdVal⟩, -, -⟩ := hRatio d 0
  have hCoeffInjective : ∀ b₁ b₂ : Fin d → ℂ, monicPolyOfCoeffs b₁ = monicPolyOfCoeffs b₂ → b₁ = b₂ :=
    fun b₁ b₂ h => (hRatio d b₂).2.2.2.1 b₁ h
  have hNearZero : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ b s ∧ ‖b s‖ < ‖b 0‖ + 1 ∧
      (s ∈ ({0}ᶜ : Set ℂ) → (monicPolyOfCoeffs (b s)).Separable) :=
    (hb.eventually_analyticAt.mono fun s hs => hs.differentiableAt).and
      ((hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.1 hsep))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hNearZero
  set Ω : Set ℂ := {w : ℂ | w.re < Real.log r} with hOmegaDef
  have hOmegaOpen : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have hOmegaConvex : Convex ℝ Ω := convex_halfSpace_re_lt _
  have hExpMem : ∀ w ∈ Ω, exp w ∈ ball (0 : ℂ) r ∧ exp w ≠ 0 := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  set c : ℂ → Fin d → ℂ := fun w => b (exp w) with hcDef10
  have hcd : ∀ w ∈ Ω, DifferentiableAt ℂ c w :=
    fun w hw => (hball _ (hExpMem w hw).1).1.comp w differentiableAt_exp
  have hSeparableOn : ∀ w ∈ Ω, (monicPolyOfCoeffs (c w)).Separable :=
    fun w hw => (hball _ (hExpMem w hw).1).2.2 (hExpMem w hw).2
  obtain ⟨F, hFc, hF⟩ := ContinuousRootSelection.exists_continuousOn_roots_of_convex hRatio hOmegaConvex hOmegaOpen
    (fun w hw => (hcd w hw).continuousAt.continuousWithinAt) hSeparableOn
  have hinj : ∀ w ∈ Ω, Function.Injective (F w) := by
    intro w hw i j hij
    have hnd := nodup_roots (hSeparableOn w hw)
    have e : Multiset.map (fun i => X - C (F w i)) Finset.univ.val =
        (Multiset.map (F w) Finset.univ.val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hF w hw, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C] at hnd
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd i (by simp) j (by simp) hij
  have hFDiff : ∀ w ∈ Ω, DifferentiableAt ℂ F w := fun w hw =>
    SimpleRootDifferentiability.differentiableAt_roots_of_injective (hcd w hw) (hFc.continuousAt (hOmegaOpen.mem_nhds hw))
      (Filter.eventually_of_mem (hOmegaOpen.mem_nhds hw) fun w' hw' => hF w' hw') (hinj w hw)
  have hshift : ∀ (w : ℂ) (z : ℂ), z.re = 0 → w ∈ Ω → w + z ∈ Ω := by
    intro w z hz hw
    simpa [hOmegaDef, hz] using hw
  obtain ⟨σ, hσ⟩ := ContinuousRootSelection.exists_perm_roots_eq_of_preconnected hOmegaConvex.isPreconnected hFc
    (G := fun w => F (w + 2 * π * I))
    (hFc.comp (continuousOn_id.add continuousOn_const)
      fun w hw => hshift w _ (by simp) hw) hSeparableOn hF
    (fun w hw => by
      have e : c w = c (w + 2 * π * I) := by simp only [hcDef10, exp_periodic w]
      rw [e]
      exact hF _ (hshift w _ (by simp) hw))
  set N := Fintype.card (Equiv.Perm (Fin d)) with hNSpec
  have hN : 0 < N := Fintype.card_pos
  have hSigmaPow : σ ^ N = 1 := pow_card_eq_one
  have hFPeriodic : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (2 * π * I)) = F w ∘ ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      have hmem : w + n * (2 * π * I) ∈ Ω := hshift w _ (by simp) hw
      have e : w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e, hσ _ hmem, ih w hw, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
  have hpos : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (N * (2 * π * I))) = F w := by
    intro n w hw
    have := hFPeriodic (n * N) w hw
    rw [pow_mul', hSigmaPow, one_pow, Equiv.Perm.coe_one, Function.comp_id] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have hper : ∀ w ∈ Ω, ∀ k : ℤ, w + k * (N * (2 * π * I)) ∈ Ω →
      F (w + k * (N * (2 * π * I))) = F w := by
    intro w hw k hk
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n w hw
    · have := hpos n _ hk
      rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (N * (2 * π * I)) + n * (N * (2 * π * I)) = w by
        push_cast; ring] at this
      exact this.symm
  set ρ := Real.exp (Real.log r / N) with hRhoDef
  have hρ : 0 < ρ := Real.exp_pos _
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hOmegaBound : ∀ ℓ : ℂ, ‖exp ℓ‖ < ρ → (N : ℂ) * ℓ ∈ Ω := by
    intro ℓ h
    rw [norm_exp, hRhoDef, Real.exp_lt_exp, lt_div_iff₀ hNPos] at h
    simp only [hOmegaDef, mem_ofPred_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    linarith
  set Y : ℂ → Fin d → ℂ := fun s => F (N * log s) with hYDef
  have hY : ∀ (s ℓ : ℂ), exp ℓ = s → ‖s‖ < ρ → Y s = F (N * ℓ) := by
    intro s ℓ hℓ hs
    have hs0 : s ≠ 0 := hℓ ▸ exp_ne_zero ℓ
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hℓ.trans (exp_log hs0).symm)
    have hmem : (N : ℂ) * log s ∈ Ω := hOmegaBound _ (by rwa [exp_log hs0])
    have hMulMem : (N : ℂ) * ℓ ∈ Ω := hOmegaBound _ (by rwa [hℓ])
    rw [hk, show (N : ℂ) * (log s + k * (2 * π * I)) = N * log s + k * (N * (2 * π * I)) by
      ring] at hMulMem ⊢
    exact (hper _ hmem k hMulMem).symm
  have hYDiff : DifferentiableOn ℂ Y (ball 0 ρ \ {0}) := by
    rintro s ⟨hs, hs0⟩
    have hsNe14 : s ≠ 0 := hs0
    apply DifferentiableAt.differentiableWithinAt
    by_cases hSlit2 : s ∈ slitPlane
    · exact (hFDiff _ (hOmegaBound (log s) (by rwa [exp_log hsNe14, ← mem_ball_zero_iff]))).comp s
        ((differentiableAt_log hSlit2).const_mul _)
    · have hneg : -s ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hSlit2 ⊢
        push Not at hSlit2
        left
        have hReNeZero : s.re ≠ 0 := fun h => hsNe14 (Complex.ext h hSlit2.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne hSlit2.1 hReNeZero)
      set ℓ : ℂ → ℂ := fun t => log (-t) + π * I with hEllDef
      have hExpLog4 : ∀ t : ℂ, t ≠ 0 → exp (ℓ t) = t := by
        intro t ht
        simp [hEllDef, exp_add, exp_log (neg_ne_zero.2 ht), exp_pi_mul_I]
      have heq : (F ∘ fun t => (N : ℂ) * ℓ t) =ᶠ[𝓝 s] Y := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht hPos12
        exact (hY t (ℓ t) (hExpLog4 t hPos12) (mem_ball_zero_iff.1 ht)).symm
      have hd : DifferentiableAt ℂ (F ∘ fun t => (N : ℂ) * ℓ t) s := by
        refine (hFDiff _ (hOmegaBound (ℓ s) ?_)).comp s ?_
        · rw [hExpLog4 s hsNe14]
          exact mem_ball_zero_iff.1 hs
        · exact (((differentiableAt_log hneg).comp s differentiableAt_id.neg).add_const _).const_mul _
      exact heq.differentiableAt_iff.1 hd
  set M : ℝ := 1 + ∑ _j : Fin d, (‖b 0‖ + 1) with hMDef
  have hYBound : ∀ s ∈ ball (0 : ℂ) ρ \ {0}, ‖Y s‖ ≤ M := by
    rintro s ⟨hs, hs0⟩
    have hsNe14 : s ≠ 0 := hs0
    have hw := hOmegaBound (log s) (by rwa [exp_log hsNe14, ← mem_ball_zero_iff])
    have hBallSpec := (hball _ (hExpMem _ hw).1).2.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (norm_root_le_one_add_sum_coeff_norms (hF _ hw) i).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_le_pi_norm (c _) j).trans hBallSpec.le
  set Y' := Function.update Y 0 (limUnder (𝓝[≠] (0 : ℂ)) Y) with hYPrimeDef
  have hYDiff3 : DifferentiableOn ℂ Y' (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ) hYDiff
      ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hYBound s hs⟩
  have hYAnalytic2 : AnalyticAt ℂ Y' 0 := hYDiff3.analyticAt (ball_mem_nhds 0 hρ)
  have hBEq : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 → b (s ^ N) = v (Y' s) := by
    intro s hs hs0
    have hw := hOmegaBound (log s) (by rwa [exp_log hs0, ← mem_ball_zero_iff])
    have e1 : Y' s = Y s := Function.update_of_ne hs0 _ _
    have e2 : exp (N * log s) = s ^ N := by rw [exp_nat_mul, exp_log hs0]
    apply hCoeffInjective
    rw [hProdVal, e1, hYDef, ← e2]
    exact hF _ hw
  have hBContAt : ContinuousAt (fun s : ℂ => b (s ^ N)) 0 := by
    exact hb.continuousAt.comp_of_eq (continuous_pow N).continuousAt (zero_pow hN.ne')
  have hVContAt : ContinuousAt (fun s => v (Y' s)) 0 :=
    (hv (Y' 0) (mem_univ _)).continuousAt.comp hYAnalytic2.continuousAt
  have h0 : b (0 ^ N) = v (Y' 0) := by
    have hEventEq : (fun s : ℂ => b (s ^ N)) =ᶠ[𝓝[≠] 0] fun s => v (Y' s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
        with s hs hs0
      exact hBEq s hs hs0
    exact tendsto_nhds_unique ((hBContAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEventEq)
      (hVContAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, Y', hN, hYAnalytic2, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [h0, hProdVal]
  · rw [hBEq s hs hs0, hProdVal]

end ArithmeticCore.MilnorWood2.RootMonodromy
