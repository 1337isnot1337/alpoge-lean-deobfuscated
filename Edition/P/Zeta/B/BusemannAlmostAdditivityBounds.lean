/- Reading edition
Uses scaled section-mass-defect bounds and parameter inequalities to prove approximate
superadditivity of the Busemann function in both arguments and an upper bound by the
reduced Gram inner product.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2.BusemannDefectBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem z_pow_le_beta {E : ZeroDensityData2 L} {c : ℕ} (hE : E.withinBounds c) : E.Z ^ c ≤ E.g.β := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have hOneLeT : 1 ≤ E.sc.T := (one_le_pow₀ hOneLeZ).trans hT
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.depth6 with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at hTPowLeBeta
    rw [pow_zero]
    exact hTPowLeBeta
  · exact hT.trans ((le_self_pow₀ hOneLeT (by omega)).trans hTPowLeBeta)

theorem centered_transfer_eq_of_first_moment_zero (E : ZeroDensityData2 L) {y : E.w.W.M.F} (hy : y.mean2 = 0) : (E.S.reduce2 y).center2 = E.S.reduce2 y := by
  show (E.S.res.restrictValue y).center2 = E.S.res.restrictValue y
  rw [← ZeroEstimates.Field.ReductionData6.reduce_centered, ZeroEstimates.centered_of_first_moment_zero hy]

theorem section_mass_defect_smul_le (E : ZeroDensityData2 L) {y z : E.w.W.M.F} (hy : y.mean2 = 0) (hz : z.mean2 = 0) (t : ℝ≥0) :
    ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (pairing2 (E.S.reduce2 y) (E.S.reduce2 z) - pairing2 y z) + 2 * (2 * (t : ℝ)) * norm2 y := by
  have hb := ZetaTheory.ImportedHeightTransferSite.b_nu_smul_le_gram_centered E.S ((2 * t) • y) z (2 * t)
  have hTransformEq6 : (E.S.reduce2 ((2 * t) • y)).center2 = (2 * t) • E.S.reduce2 y := by
    show (E.S.res.restrictValue ((2 * t) • y)).center2 = (2 * t) • E.S.res.restrictValue y
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, Filtration2.truncation_smul, ← ZeroEstimates.Field.ReductionData6.reduce_centered, ZeroEstimates.centered_of_first_moment_zero hy]
  have hyc : norm2 ((2 * t) • y).center2 = ((2 * t : ℝ≥0) : ℝ) * norm2 y := by
    rw [Filtration2.truncation_smul, ZeroEstimates.centered_of_first_moment_zero hy, normOf_smul]
  rw [hTransformEq6, centered_transfer_eq_of_first_moment_zero E hz, inner_smul_left2, hyc] at hb
  have e : ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.nu2 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * pairing2 y z := by
    unfold ZeroEstimates.sectionMassDefect
    rw [inner_smul_smul]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem defect_error_terms_le_Q {Z P Q ε d ny nz normBound5 Δ : ℝ} (hDataZ : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hPowDvdPow : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hLevelAux4 : 0 ≤ normBound5) (hns : normBound5 ≤ 2 * Z) (hDiffNonneg5 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + normBound5 * √(Δ / 2) ≤ Q := by
  have hZPos : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZPos.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have hQPos2 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPos 30)) hQ
  have hHundredPowLeZPow : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) hDataZ n
  have hZPowEightLower : 40000 ≤ Z ^ 8 := by have := hHundredPowLeZPow 8; norm_num at this; linarith
  have hZPowTenLower : 1600 ≤ Z ^ 10 := by have := hHundredPowLeZPow 10; norm_num at this; linarith
  have hZPowTwentyLower : 20000 ≤ Z ^ 20 := by have := hHundredPowLeZPow 20; norm_num at this; linarith
  have hZPowTwentyNineLower : 200 ≤ Z ^ 29 := by have := hHundredPowLeZPow 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hPSqLePCube : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hOneLeZPowSeven : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have hScalarCondition : 0 < t := mul_pos (mul_pos hQPos2 hP0) (mul_pos hP0 (pow_pos hZPos 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have hQtEq : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have hDeltaUpper : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at hDeltaUpper
  have hScaledZLeQ : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hZPowTwentyNineLower hZPos.le, mul_le_mul_of_nonneg_right (hP2.trans hPSqLePCube) (pow_nonneg hZPos.le 30)]
  have hScaledPSqZPowLeQ : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hZPowTwentyLower hA, mul_le_mul_of_nonneg_right hPSqLePCube (pow_nonneg hZPos.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have hdSqLe : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ hPowDvdPow hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [hdSqLe, hh]
  have hDeltaDivLe : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have hQSqDivZPowLe : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos hZPos 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hZPowTenLower (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 hOneLeZPowSeven
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 hScaledZLeQ)]
    linarith [hDeltaUpper, e2, hQtEq, hQSqDivZPowLe, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hQPos2.le (by linarith), ?_⟩
    have hIneqAux2 : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hZPos 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg hQPos2.le (by linarith)
      nlinarith [hh]
    have hQuotientSqEq : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [hQuotientSqEq]
    have hQSqDivZPowDouble : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [hQSqDivZPowDouble] at hDeltaUpper
    nlinarith [hDeltaUpper, e2, hIneqAux2, h4]
  have hScaledSqrtDeltaLe : normBound5 * √(Δ / 2) ≤ Q / 25 := by
    calc normBound5 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, hDeltaDivLe, hScaledSqrtDeltaLe]

end ZetaTheory.ZeroDensityData2.BusemannDefectBounds

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field BusemannDefectBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem busemann_box_add_ge : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.mean2 = 0 → z.mean2 = 0 → norm2 y ≤ E.Z ^ κ → norm2 z ≤ E.Z ^ κ →
      pairing2 (E.S.reduce2 y) (E.S.reduce2 z) - pairing2 y z ≤ (E.Z ^ k')⁻¹ → E.S.volume3 n = 0 → dist n ImportedChain.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz hTransformEq6 hvol hdist => ?_⟩
  have hDataZ := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : 1 ≤ E.Z := by linarith
  obtain ⟨zPow, hZPowEq⟩ : ∃ zPow, zPow = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have hZLeZPow : E.Z ≤ zPow := by rw [hZPowEq]; exact le_self_pow₀ hOneLeZ (by omega)
  have hHundredLeZPow : 100 ≤ zPow := hDataZ.trans hZLeZPow
  have hZPowPos : 0 < zPow := by linarith
  have hκ : E.Z ^ κ ≤ zPow := by rw [hZPowEq]; exact pow_le_pow_right₀ hOneLeZ (by omega)
  have hβ : zPow ^ (4 * k + 30) ≤ E.g.β := by
    rw [hZPowEq, ← pow_mul]; exact z_pow_le_beta hE
  have hBetaPos5 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hZPowPos _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have hNormYLeZPow : norm2 y ≤ zPow := hny.trans hκ
  have hNormZLeZPow : norm2 z ≤ zPow := hnz.trans hκ
  have hns : norm2 (y ⊞₂ z) ≤ 2 * zPow := by
    have h1 := normOf_box_sq y z
    have h3 : pairing2 y z ≤ norm2 y * norm2 z := (le_abs_self _).trans (abs_inner_le_norm_mul_norm y z)
    have h4 : norm2 y * norm2 z ≤ zPow * zPow := mul_le_mul hNormYLeZPow hNormZLeZPow (normOf_nonneg _) hZPowPos.le
    have h5 : norm2 y ^ 2 ≤ zPow ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hNormYLeZPow 2
    have hNormZSqLeZPowSq : norm2 z ^ 2 ≤ zPow ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hNormZLeZPow 2
    exact sq_le (normOf_nonneg _) (by linarith) (by nlinarith [h1, h3, h4, h5, hNormZSqLeZPowSq])
  obtain ⟨P, hP⟩ : ∃ P, P = zPow ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have hZPowKLeP : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ hZPos.le hZLeZPow k
  obtain ⟨Q, hQDef⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have hBetaEqQP : E.g.β = Q * P := by rw [hQDef, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have hPCubeZPowLeQ : P ^ 3 * zPow ^ 30 ≤ Q := by
    have hZPowFactorization : zPow ^ (4 * k + 30) = P ^ 3 * zPow ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [hZPowFactorization, hBetaEqQP] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have hBetaZPowEq : E.g.β * zPow ^ (k + 7) = Q * P * (P * zPow ^ 7) := by rw [hBetaEqQP, pow_add, ← hP]
  have hZPowEqPFourthMul : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * zPow ^ 24 := by
    rw [pow_mul, ← hZPowEq, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * zPow ^ (k + 7)).toNNReal with ht
  have hCastTEq : (t : ℝ) = Q * P * (P * zPow ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg hBetaPos5.le (pow_nonneg hZPowPos.le _)), hBetaZPowEq]
  have hScalarCondition : 0 < t := by
    rw [← NNReal.coe_pos, hCastTEq]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPowPos 30)) hPCubeZPowLeQ) hP0)
      (mul_pos hP0 (pow_pos hZPowPos 7))
  have hVolumeTransfer := ZetaTheory.ImportedHeightTransferSite.b_box_add_lower_bound_of_section_defect E.S.stageFactor hy hz n hvol hScalarCondition
  have hD1 := section_mass_defect_smul_le E hy hz t
  have hInnerBound := section_mass_defect_smul_le E hz hy t
  rw [inner_comm (E.S.reduce2 z), inner_comm z] at hInnerBound
  rw [hCastTEq] at hVolumeTransfer hD1 hInnerBound
  have hε : pairing2 (E.S.reduce2 y) (E.S.reduce2 z) - pairing2 y z ≤ 2 / (P ^ 4 * zPow ^ 24) := by
    rw [← hZPowEqPFourthMul, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg hZPos.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n ImportedChain.o ≤ Q * P * zPow * zPow ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg hBetaPos5.le hZPos.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * zPow := by rw [hBetaEqQP, hZPowEq, pow_succ]; ring
    rw [hA, e1] at hdist
    have hQPProductNonneg : 0 ≤ Q * P * zPow := mul_nonneg (by rw [← hBetaEqQP]; exact hBetaPos5.le) hZPowPos.le
    have : Q * P * zPow * 1 ≤ Q * P * zPow * zPow ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hQPProductNonneg
    linarith
  have hSmulYFirstMomentZero : ((2 * t) • y).mean2 = 0 := by rw [Filtration2.degree_smul, hy, mul_zero]
  have hSmulZFirstMomentZero : ((2 * t) • z).mean2 = 0 := by rw [Filtration2.degree_smul, hz, mul_zero]
  have hDiffNonneg5 := add_nonneg (ZeroEstimates.section_mass_defect_nonneg E.S.stageFactor hSmulYFirstMomentZero hSmulZFirstMomentZero) (ZeroEstimates.section_mass_defect_nonneg E.S.stageFactor hSmulZFirstMomentZero hSmulYFirstMomentZero)
  have key := defect_error_terms_le_Q hHundredLeZPow hP1 hPCubeZPowLeQ hε dist_nonneg hd hNormYLeZPow hNormZLeZPow (normOf_nonneg _) hns hDiffNonneg5
    (add_le_add hD1 hInnerBound)
  have hQLeBetaMulInv : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hQDef]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hZPos k) hZPowKLeP) hBetaPos5.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ hVolumeTransfer
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, hQLeBetaMulInv]

theorem busemann_nu_box_add_ge : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ y u w : E.w.W.M.F, y.mean2 = 0 → u.mean2 = 0 → w.mean2 = 0 → norm2 y ≤ E.Z ^ κ → norm2 u ≤ E.Z ^ κ →
      norm2 w ≤ E.Z ^ κ → pairing2 (E.S.reduce2 u) (E.S.reduce2 w) - pairing2 u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.nu2 (E.A • u)) + E.A * pairing2 y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.nu2 (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny hNormU hNormEq hTransformEq6 => ?_⟩
  have hDataZ := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := z_pow_le_beta hE
  have hBetaPos5 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hZPos _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg hBetaPos5.le hZPos.le)
  have hSmulUFirstMomentZero : (E.A • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hSmulWFirstMomentZero : (E.A • w).mean2 = 0 := by rw [Filtration2.degree_smul, hw, mul_zero]
  have hRestrictionBound := ZetaTheory.ImportedHeightTransferSite.b_nu_boxAdd_lower_bound E.S.res hy hSmulUFirstMomentZero hSmulWFirstMomentZero
  have hr1 : (E.S.res.restrictValue (E.A • u)).center2 = E.A • E.S.reduce2 u := by
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, Filtration2.truncation_smul]; exact congrArg _ (centered_transfer_eq_of_first_moment_zero E hu)
  have hRestrictionSmulEq : (E.S.res.restrictValue (E.A • w)).center2 = E.A • E.S.reduce2 w := by
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, Filtration2.truncation_smul]; exact congrArg _ (centered_transfer_eq_of_first_moment_zero E hw)
  rw [hr1, hRestrictionSmulEq, inner_smul_smul, inner_smul_smul, normOf_smul, inner_comm y (E.A • w), inner_smul_left2, inner_comm w y, ← smul_box] at hRestrictionBound
  have hGramIdentity : E.S.b y (E.S.nu2 (E.A • u)) + (E.A : ℝ) * pairing2 y w -
      norm2 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * pairing2 (E.S.reduce2 u) (E.S.reduce2 w) - (E.A : ℝ) * (E.A : ℝ) * pairing2 u w +
        2 * ((E.A : ℝ) * norm2 w))) ≤ E.S.b y (E.S.nu2 (E.A • (u ⊞₂ w))) := hRestrictionBound
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hQPos : 0 < q := by rw [hq]; positivity
  have hZPowEqPSqQSq : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have hZPowEqQCubePSq : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [hZPowEqQCubePSq] at hβ
  rw [hZPowEqPSqQSq] at hTransformEq6
  rw [← hq] at hny hNormEq
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have hMNonneg : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg hBetaPos5.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 hQPos.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * pairing2 (E.S.reduce2 u) (E.S.reduce2 w) - (E.A : ℝ) * (E.A : ℝ) * pairing2 u w ≤ M ^ 2 / 4 := by
    have hAMulSelfNonneg : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hTransformEq6 hAMulSelfNonneg
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have hMSqDivZSqLe : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * norm2 w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * norm2 w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left hNormEq (mul_nonneg hBetaPos5.le hZPos.le)
    have hIneqAux2 : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hScaledPSqQCubeLeBeta : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [hIneqAux2, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * norm2 w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left hScaledPSqQCubeLeBeta hBetaPos5.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * pairing2 (E.S.reduce2 u) (E.S.reduce2 w) - (E.A : ℝ) * (E.A : ℝ) * pairing2 u w +
      2 * ((E.A : ℝ) * norm2 w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨hMNonneg, hX⟩
  have hfin : norm2 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * pairing2 (E.S.reduce2 u) (E.S.reduce2 w) -
      (E.A : ℝ) * (E.A : ℝ) * pairing2 u w + 2 * ((E.A : ℝ) * norm2 w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) hQPos.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [hGramIdentity, hfin]

theorem busemann_nu_le_gram_reduce : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ y u : E.w.W.M.F, y.mean2 = 0 → u.mean2 = 0 → norm2 y ≤ E.Z ^ κ →
      E.S.b y (E.S.nu2 (E.A • u)) ≤ E.A * pairing2 (E.S.reduce2 y) (E.S.reduce2 u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have hDataZ := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hb := ZetaTheory.ImportedHeightTransferSite.b_nu_smul_le_gram_centered E.S y u E.A
  rw [centered_transfer_eq_of_first_moment_zero E hy, centered_transfer_eq_of_first_moment_zero E hu, ZeroEstimates.centered_of_first_moment_zero hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := z_pow_le_beta hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos hZPos k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * norm2 y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have hTwoLeZSq : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny hTwoLeZSq (by norm_num) hq, normOf_nonneg y]
  linarith [hb, e, h1, h2]

theorem exists_z_pow_le_sqrt_beta : ∀ j : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have hZPos : 0 ≤ E.Z := by linarith [E.hundred_le]
  have h := z_pow_le_beta hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end ZetaTheory.ZeroDensityData2

end
