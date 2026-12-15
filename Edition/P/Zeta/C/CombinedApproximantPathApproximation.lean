/- Reading edition
Assuming band approximants exist, shows that combined approximants built from
band-constant weights and nondegenerate inputs satisfy a path approximation with
polynomially controlled radius, defect and precision in S.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.A.ApproximantComparisonAcrossPrimes
public import P.Zeta.S.ScaleParameterArithmetic
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem combinedApproximant_pathApproximation (hH : BandApproximantExists) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ),
    TowerSandwichBounds c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.IsBandConstant (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (X : ∀ α, SampleDomain → ZMod (q α)), Uniform2 (fun ω α => X α ω) →
      w.PathApproximation (w.combinedApproximant J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, hcH⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨hMWidth, -⟩, hW⟩ := hM.width_params_exist
  have hHundredLeS : (100 : ℝ) ≤ S := hM.logBound2.trans hM.valLeOne
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSPowPos : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.hSPowLeT3
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, hDepthExpLower, h7, hWLast⟩ := hW
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans h3
  have hOneLeBetaS : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le hOneLeBeta hS1
  have hBetaSLeBetaT : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) hBetaSLeBetaT _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have hWAtS : GridParameters (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.hKLe12, hM.scaled_bound_le.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, hDepthExpLower,
      fun P hP => ?_, hWLast⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (hSPowPos _) hSc
    gcongr
  have hW' : GridParameters cH sc g S := GridParameters.antitone_exponent2 hWAtS hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hSDivInvPow20Le : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hOneLeBeta) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ hOneLeBetaS (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := hM.depthBound2.trans hM.valLeOne, hundred_le_T := hHundredLeS,
      threshold_le_half := le_rfl, tPowInvPos := inv_pos.2 hS0, power_bound := (one_div S).ge, tauPos := by positivity,
      tauBound2 := le_rfl, lambdaLe := hSDivInvPow20Le }
  have hValidScale6 : GridParameters cH sc' g sc'.T := hW'
  have hqLowerBound : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ hOneLeBetaS (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have hqLeExpT : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have hQAlphaPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp hQAlphaPos).1 ((hlq α).trans hM.valLeOne)
  have K : ∀ α, w.RationalApproximantFamily sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (hcH w sc' g hValidScale6 (a α) (q α) (J α).toBoundedStep (ha α) (J α).le_one (hqLowerBound α) (hqLeExpT α))
  have he0 : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one (by linarith)]; exact hOneLeT)
  have heLeInvSPow : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := hMWidth
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (hSPowPos _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (hSPowPos _) (pow_le_pow_right₀ hS1 (by omega))
  have hTauLeInvSPow : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := heLeInvSPow
  have hErrorLeInvSq : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact heLeInvSPow.trans (inv_anti₀ (hSPowPos _) (pow_le_pow_right₀ hS1 (by omega)))
  have hInvPowLeTenth : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have hInvSPowPos : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (hSPowPos _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.hSPowLeT3.trans sc.threshold_le_half)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ hOneLeBeta (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ hOneLeBetaS (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.scaleCondition
  have hXEach : ∀ α, Uniform2 (X α) := nondegenerate_component3 hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    ApproximantComparison.dist_approximants_le_six_mul w (J α) (K α) (hXEach α) hTauLeInvSPow hR hB hInvSPowPos hErrorLeInvSq hInvPowLeTenth (hInvPowLeTenth.trans (by norm_num))
  obtain ⟨N, hNDef⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [hNDef]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [hNDef]; push_cast; linarith
  obtain ⟨hParamFirst, hParamSecond, hParamThird⟩ := ApproximantComparison.scale_parameter_inequalities (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) hHundredLeS (one_le_pow₀ hS1) hOneLeBeta hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have hProdBound : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left hParamSecond (by positivity)).trans (hParamThird.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ hOneLeBeta (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (by rw [hNDef, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (hXEach α))
    (fun α _ => (K α).approx _ (hXEach α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) hInvSPowPos
    (hInvPowLeTenth.trans (by norm_num)) one_pos rfl hProdBound
  simp only [one_smul] at hA
  have hUnivEvalEq : w.combinedApproximant J X = coneSum Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (coneSum Finset.univ fun α => (K α).Y (X α)) (w.combinedApproximant J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [hUnivEvalEq, dist_comm]
    refine (ApproximantComparison.dist_finset_box_sum_le4 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine hParamFirst.trans (le_of_eq ?_)
    ring
  · refine hParamSecond.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have hInvSPowNonneg : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (hSPowPos _)).le
    have hInvSLe : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hHundredLeS
    have hSMulInv : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have hTwentyNLeFortyS : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 hInvSPowPos.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have hFortySixSEq : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [hSMulInv]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hInvSLe hInvSPowNonneg
      linarith
    calc dist y (w.combinedApproximant J X) ≤ dist y (coneSum Finset.univ fun α => (K α).Y (X α)) +
          dist (coneSum Finset.univ fun α => (K α).Y (X α)) (w.combinedApproximant J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end ZetaTheory
