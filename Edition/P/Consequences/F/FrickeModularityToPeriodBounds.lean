/- Reading edition
Combines Fricke modularity and level divisibility estimates to transfer two assumed bounds
to period bounds for globally minimal integral Weierstrass curves.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem rpow_le_of_level_dvd {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have hMLe : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) hMLe hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem exists_fricke_form_with_level_bounds (hU : CompatiblePeriodPairExists) (hE : WeierstrassLFunction)
    (hF : MinimalLevelOfFrickeEigenform) (hC : weightedRadicalDividesLevel) (hL : MinimalLevelDividesWeightedRadicalMul) (hMod : WeierstrassFrickeModularity)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), isCompatibleModularCurveData W L f ∧
      IsFrickeEigenform f ∧ curveWeightedRadical W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W := by
  have hDeltaQ : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have hDeltaC : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ hDeltaQ
  obtain ⟨L, hL2⟩ := hU _ hDeltaC
  have ha := hE W hΔ hW
  have hFApp := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, hL2, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha hFApp⟩

theorem modularity_to_period_bounds : ModularityToPeriodBoundsReduction := by
  intro hU hE hF hC hL _ _ hScoreBound hExtra hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := hScoreBound δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := exists_fricke_form_with_level_bounds hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, hRelation, hDBound⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, hRelation, ?_⟩
    have hPowerBound23 := rpow_le_of_level_dvd (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have hMPowPos2 : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hCNonneg : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) hMPowPos2
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := hDBound
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (curveWeightedRadical W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left hPowerBound23 hCNonneg
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (curveWeightedRadical W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := hExtra r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := exists_fricke_form_with_level_bounds hU hE hF hC hL hMod W hΔ hW
    have hadm : AdmissibleLFunctionExponent f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have hThetaNonneg : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have hThetaLe : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have hPowerBound23 := rpow_le_of_level_dvd (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have hMPowPos2 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
              heightPairingDet2 (W.baseChange ℚ) P := hB
        _ = C * (realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left hPowerBound23 hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + θ + δ) *
              realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) hMPowPos2
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
          heightPairingDet2 (W.baseChange ℚ) P = C * (realPeriod (W.map (Int.castRingHom ℝ)) *
            heightPairingDet2 (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end ArithmeticResults
