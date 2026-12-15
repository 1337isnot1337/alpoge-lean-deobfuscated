/- Reading edition
Bounds log²(2x) by any positive power of x up to a constant and combines complex invariant
size estimates with the assumed arithmetic bounds.
-/

module
public import P.Consequences.E.EichlerPeriodsAndModularDegreeBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace InvariantSizeBoundOfJointEstimates

theorem log_two_mul_sq_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have hTwoXPos : 0 < 2 * x := by linarith
  have hLogNonneg : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div hTwoXPos.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add hTwoXPos, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ hLogNonneg h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem complex_invariant_size_pos2 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
  unfold invariantSize
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have hC4Zero : W.c₄ = 0 := by
    by_contra hNonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using hNonzero)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have hC6Zero : W.c₆ = 0 := by
    by_contra hNonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using hNonzero)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [hC4Zero, hC6Zero] at hrel
  apply hΔ
  omega

theorem complex_invariant_size_le_integer_max (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold invariantSize
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end InvariantSizeBoundOfJointEstimates

open InvariantSizeBoundOfJointEstimates

theorem assemble_invariant_size_bound : InvariantSizeBoundOfJointEstimates := by
  intro hLE hCB hNewform hML hDFamily hBControl hPeriodLattice hGAux δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := hBControl (δ / 3) (by positivity)
  obtain ⟨C₃, hC3Bound⟩ := hGAux (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := log_two_mul_sq_le_const_mul_rpow (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, hMinModel, hper, hM, hcoeff⟩
  have hE := hLE W hΔ hMinModel
  have hN := hNewform W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, hcBound, hGenCond⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, hDBound⟩ := hDFamily M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff hGenCond
  refine ⟨c, D, hc1, hGenCond, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) hcBound 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : peterssonNormSquared f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := invariantSize (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := complex_invariant_size_pos2 hΔ
  have hNM : (curveWeightedRadical W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have hSBound : S ≤ max C₃ 1 * (curveWeightedRadical W : ℝ) ^ (6 + 2 * δ) :=
    (complex_invariant_size_le_integer_max W).trans ((hC3Bound W hΔ hMinModel).trans (by gcongr; exact le_max_left _ _))
  have hSRootBound : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (curveWeightedRadical W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := hPeriodLattice _ L hper
  have hSRootPos : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hSInvRootPos : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have hCovolPos : 0 < periodCovolume L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * periodCovolume L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * periodCovolume L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * periodCovolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f := hDBound
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have hMPowEq : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add hMPos, ← Real.rpow_add hMPos]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * periodCovolume L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * periodCovolume L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← hMPowEq]
      ring

end ArithmeticResults
