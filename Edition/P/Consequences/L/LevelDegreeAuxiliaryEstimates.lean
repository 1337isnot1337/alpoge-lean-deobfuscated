/- Reading edition
Establishes elementary logarithm and power estimates plus positivity and integer bounds
for the invariant size of an integral curve, then assembles them into the level degree
bound from auxiliary bounds.
-/

module
public import P.Consequences.E.ExplicitLevelOnlyDegreeConstants

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_sq_le_rpow_bound (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with hEpsDef
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have hEpsLe : ε ≤ 1 := by
    rw [hEpsDef, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hTwoXPos : 0 < 2 * x := by linarith
  have hLogNonneg : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div hTwoXPos.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add hTwoXPos, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have hTwoPowLe : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hEpsLe
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [hEpsDef]
    field_simp
    ring
  have hXPowNonneg : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ hLogNonneg h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hXPowNonneg
      exact mul_le_mul_of_nonneg_right hTwoPowLe (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem rpow_sixth_le_add_one {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem invariant_size_pos_of_disc_ne_zero {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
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

private theorem invariant_size_le_max_int_invariants (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold invariantSize
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem level_degree_bound_of_auxiliary_bounds_proof : LevelDegreeBoundOfAuxiliaryBounds := by
  intro c P S hLE hCB hNewform hML hDFamily hBControl hPeriodLattice hGAux n W L M f ⟨hΔ, hCurveCond, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hDeltaDef
  have hDeltaPos : 0 < δ := by positivity
  have hE := hLE W hΔ hCurveCond
  have hN := hNewform W M f _ hΔ hE hcoeff
  obtain ⟨k, hOneLeK, hKAux, hPrimeEval⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, hDBound⟩ := hDFamily M f _ k L hM hOneLeK (by simp [hE.2.1]) hcoeff hPrimeEval
  refine ⟨k, D, hOneLeK, hPrimeEval, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) hKAux 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_sq_le_rpow_bound n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [hDeltaDef]
    push_cast
    field_simp
    ring
  have hPf : peterssonNormSquared f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := hBControl (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := invariantSize (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := invariant_size_pos_of_disc_ne_zero hΔ
  have hNM : (curveWeightedRadical W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have hSzLe : sz ≤ (S n : ℝ) * (curveWeightedRadical W : ℝ) ^ (6 + δ) :=
    (invariant_size_le_max_int_invariants W).trans (hGAux n W hΔ hCurveCond)
  have hSzRootLe : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (curveWeightedRadical W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le hSzLe (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (rpow_sixth_le_add_one (by positivity)) _ (by positivity)
          (by positivity)
        calc (curveWeightedRadical W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := hPeriodLattice _ L hper
  have hSzRootPos : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hSzInvRootPos : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have hCovolPos : 0 < periodCovolume L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * periodCovolume L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * periodCovolume L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * periodCovolume L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * peterssonNormSquared f := hDBound
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have hMPowEq : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add hMPos, ← Real.rpow_add hMPos]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hCoeffNonneg : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * periodCovolume L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * periodCovolume L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) hCovolPos.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← hMPowEq]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi hCoeffNonneg
    _ = (levelDegreeConstant c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [levelDegreeConstant]
      push_cast
      ring

end ArithmeticResults
