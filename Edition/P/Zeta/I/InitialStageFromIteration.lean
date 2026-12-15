/- Reading edition
Shows that, given an iteration hypothesis and parameter constraints, every sufficiently
large x yields initial stage data whose expansion dominates with explicit size, error and
offset bounds.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.A.AsymptoticPowerLogBounds
public import P.Zeta.L.LargeParameterNumericBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

set_option maxHeartbeats 800000 in
theorem exists_initial_stage_of_iteration : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), StageGrowthAt (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' powExponent h₀ : ℝ) (cutBoxAtSix : ℕ), 0 < ϑ → 12 ≤ powExponent → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈powExponent⌉₊ + cG + cS + 20) ≤ cutBoxAtSix → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ), sc.n = n → x ^ cutBoxAtSix ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → UniformGoodModuli w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ powExponent →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      ScaleBounds7 cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      stageDominates w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ powExponent ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' powExponent h₀ cutBoxAtSix hTheta13 hParam hh₀ hH0Aux B
  obtain ⟨x₁, hx₁⟩ := LargeParameterBounds.large_x_numeric_bounds CP ϑ powExponent A' h₀ B cG cS cutBoxAtSix hTheta13 hParam hh₀ hH0Aux
  obtain ⟨x₂, hx₂⟩ := AsymptoticBounds.eventually_add_mul_le_mul_log_sq c₂ CP ϑ hTheta13
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη hEtaLeInvX n hxn hnx w sc h hn hT hYNonneg hTY hYBound hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard hGOne hGSq he₀
    hz hs1 hSqrtLe4 hParams18 hDirLatticeFormula
  obtain ⟨hx1, hLogX, hn1, hnLeX, hGrowth, hb, hc, hB, hcs, hTBound, h5, ho, he, hStepLe, hStepAux, hJoint, hUT, hM, hρ, hEquivAux, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have hX2Inst := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn hGSq he₀
  have hNCastNonneg : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTNonneg : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLogYNonneg : 0 ≤ Real.log sc.Y := hYNonneg.le
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLogNLeLogX : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnLeX
  have hHNonneg : 0 ≤ h := le_trans (pow_nonneg hTBound.le _) hParams18.threshold_le_half
  have hNLogSqLeSide : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hNCastNonneg
    refine le_trans (pow_le_pow_right₀ hLogX (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) hLogTwoPos hLogTwoLeOne
  have hCastLeSide : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans hX2Inst hNLogSqLeSide
  have hExponentLeSide : e₀ + (G + 1) * m ≤ side := by exact_mod_cast hCastLeSide
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := hSqrtLe4
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb hNCastNonneg
      _ = (n : ℝ) ^ 2 := by ring
  have hIteLeSide : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) hCastLeSide
    · exact le_rfl
  obtain ⟨E₁, hE1Def⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have hEOneNonneg : 0 ≤ E₁ := by rw [hE1Def]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) hLogNNonneg
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left hLogNLeLogX (le_max_right CP 0); linarith
  have hE1Le : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [hE1Def]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have hNLeSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hNPowPos : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one hNPowPos]; exact one_le_pow₀ hn1
  have hD : stageDegreeBound2 h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      stageDegreeBound2 h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [hE1Def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hLogNNonneg
    simp only [stageDegreeBound2]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg hHNonneg (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := hDirLatticeFormula
  obtain ⟨S₁, hS₁⟩ := HasLocalProductExpansion.mono hD le_rfl le_rfl le_rfl S
  have hApprox : PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have hProfileLe : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) hExponentLeSide
  have hProfileZero : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have hPowLeTwoPow : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ hLogTwoPos, ← div_mul_eq_mul_div]; exact hGOne
    rw [← Real.rpow_natCast_mul hNCastNonneg, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have hLogSumLe : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) hLogTNonneg]
  have hScaledLe : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((hIteLeSide s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have hNLeN4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have hE1LeN4 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have hRpowLe : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul hNCastNonneg]; push_cast; exact le_of_eq (by congr 1; ring)
  have hNegRpowNonneg : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hTBound.le _
  have hLogTwoPowBound : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (hIteLeSide s) hLogTwoPos.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right hSqrtLe4 hLogTwoPos.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ hLogTwoPos.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have hLogSumBound5 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hLogTwoPos.le
    push_cast at hz
    linarith
  have hLogYBound2 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have hCGLeN : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul hCGLeN hTY hLogTNonneg hNCastNonneg
    linarith
  have hLogYLeCube : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have hLogYScaledLe : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left hLogYLeCube hNCastNonneg
    have hNMulCube : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have hXPowNonneg : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have hLogCombNonneg : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogFiveNonneg) (mul_nonneg (Nat.cast_nonneg _) hLogTNonneg)
  have hLogCombLe : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) hLogFiveNonneg hNCastNonneg
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY hLogTNonneg hNCastNonneg
    have hNLogYNonneg : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg hNCastNonneg hLogYNonneg
    linarith
  have hIterBase : HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have hCsLogLe : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have hCsLogYLe : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hLogYNonneg
    linarith
  have hCardMulPowBound : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ powExponent := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) hGrowth w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm hProfileLe hProfileZero hPowLeTwoPow a7 hLogSumLe hScaledLe hNLeN4 hEOneNonneg hE1LeN4 hRpowLe hNegRpowNonneg
    ho hLogTwoPowBound hLogSumBound5 hLogYBound2 hLogYScaledLe hStepLe hXPowNonneg hStepAux hLogCombNonneg hLogCombLe hIterBase hParams18 hCardMulPowBound S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg hEOneNonneg (by positivity), ?_, ?_, hρ, ?_, ?_, hEquivAux, hδ η hη hEtaLeInvX, S', hS' hApprox⟩
  · rw [hE1Def] at hEOneNonneg ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul hNCastNonneg]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem exponent_budget_le_n_log_sq : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ hTheta13 => AsymptoticBounds.eventually_add_mul_le_mul_log_sq c₂ CP ϑ hTheta13

end ZetaTheory.ProfileFamilyConstruction
