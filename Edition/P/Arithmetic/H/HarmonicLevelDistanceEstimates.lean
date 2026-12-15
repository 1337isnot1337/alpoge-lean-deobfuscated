/- Reading edition
Combines a squared distance inequality for scaled filtration sums with numerical estimates
on radii, defects, and node counts in the harmonic level argument.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (branchSpace)

namespace harmonicLevelEstimate

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold norm2
  linarith [dist_triangle x y 0]

variable [CompleteCATZeroSpace X]

theorem dist_sq_smul_box_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * pairing2 h q + W ^ 2 * norm2 q ^ 2 + 2 * W * pairing2 q V := by
  have h₁ := inner_box_left_of_compatible h (W • q) V
  rw [inner_smul_right2] at h₁
  have h₂ := normOf_box_sq (W • q) V
  rw [normOf_smul, inner_smul_left2, mul_pow] at h₂
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, h₂]
  linarith

theorem norm_box_le_add (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : norm2 x = ν) (hy : norm2 y = ν) : norm2 (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := normOf_box_sq x y
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [normOf_nonneg (x ⊞₂ y)]

end Cone

theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem intermediate_bounds_of_final_bound {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 7 by norm_num)
  have htLePowTen : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hKLeLCube : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have hSeventhPowerBound : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hLBound : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hKLeLCube, hKLeLCube.trans (mul_le_mul_of_nonneg_left hu3 hLBound)⟩

theorem weighted_pairing_lower_bound {u L K ν D μ S gamma2 gammaLower beta2 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (hRadiusLower : L * u / 2 ≤ ν) (hRadiusUpper : ν ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ gamma2) (hq : gamma2 - gammaLower ≤ beta2 * (3 * u)) (hNormStep : beta2 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ gammaLower := by
  set M := L * u with hMDef
  set δ := D / (ν - 1) with hδ
  have hNuSq : 2 ≤ ν := by nlinarith
  have hNuDeltaEq : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have hDeltaNonneg : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hDeltaLeEightM : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hBLeKNu : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ gamma2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have e3 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left hBLeKNu (by linarith)
  have hScaledBLe : beta2 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right hNormStep (by linarith)
  have hKTermLe : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L := mul_le_mul_of_nonneg_left hRadiusUpper (by positivity)
  have hkTermLe : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left hRadiusUpper (by positivity)
  have hKMLeLCubeM : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have hLCubeMEq : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [hMDef]; ring
  have hSumLeKM : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, hMDef]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← hNuDeltaEq, hB]; ring
  nlinarith

theorem normalized_error_sum_bound {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4))
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hHalfLeWPow : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have hWNonneg : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left hHalfLeWPow (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem scale_transfer_props {p n j : ℕ} {t η l : ℝ} (hR : HarmonicBalance p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (exists_balanced_address_split t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (exists_balanced_address_split t : ℝ) ∧
    44 * (exists_balanced_address_split t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (exists_balanced_address_split t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ lineNorm η l j ∧ lineNorm η l j ≤ lo η l ∧ 0 ≤ scaleGapProduct η l ∧
    scaleGapProduct η l ≤ lo η l ^ 2 * dyadicScale η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ scaleGapProduct η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    dyadicScale η ≤ t⁻¹ ^ 2 ∧ exists_balanced_address_split t + 2 ≤ p := by
  have joinShiftedUnit : LevelStepLifting.UnitIntervalModel η l := LevelStepLifting.joinShiftedUnit hR.par.hEtaPos hR.par.hEtaLt (by linarith [hR.par.routing_lower_bound])
  have htPos : (0 : ℝ) < t := by linarith [hR.hundred_le_lam]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ htPos.ne'
  have hPowLeCeil : t ^ 7 ≤ (exists_balanced_address_split t : ℝ) := Nat.le_ceil _
  have hCeilLePowAddOne : (exists_balanced_address_split t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHalfPowLeLo : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) joinShiftedUnit.lower_scale_ge_fifteen_sixteenths
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := intermediate_bounds_of_final_bound hR.hundred_le_lam htu hPowLeCeil hCeilLePowAddOne hHalfPowLeLo
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.hundred_le_lam]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ dyadicScale η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ dyadicScale η := joinShiftedUnit.bot_le2
  have hw1 : dyadicScale η ≤ t⁻¹ ^ 2 := by
    calc dyadicScale η ≤ η := joinShiftedUnit.variance_le_two
      _ = t⁻¹ ^ 2 := hR.width
  have hLBound : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hInvHalfLeSqrt : t⁻¹ / 2 ≤ √((2 * j + 1) * dyadicScale η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hSqrtLeOne : √((2 * j + 1) * dyadicScale η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hOrderLeTwoT : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul hOrderLeTwoT hw1 (by linarith) (by linarith)
    nlinarith
  have hRadiusLower : lo η l * t⁻¹ / 2 ≤ lineNorm η l j := by
    have := mul_le_mul_of_nonneg_left hInvHalfLeSqrt hLBound
    rw [lineNorm]
    linarith
  have hRadiusUpper : lineNorm η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hSqrtLeOne hLBound
    rw [lineNorm]
    linarith
  have hD0 : 0 ≤ scaleGapProduct η l := by
    have : 0 ≤ hi2 η l - lo η l := by unfold hi2 lo; nlinarith [hR.par.hEtaPos, hR.par.routing_lower_bound]
    exact mul_nonneg hLBound this
  have hDiffAux : scaleGapProduct η l ≤ lo η l ^ 2 * dyadicScale η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left joinShiftedUnit.len hLBound
    have h₂ : η * dyadicScale η ≤ t⁻¹ ^ 4 := by
      have e : η * dyadicScale η = t⁻¹ ^ 2 * dyadicScale η := congrArg (· * dyadicScale η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [scaleGapProduct]
    nlinarith
  have hD : scaleGapProduct η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * dyadicScale η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hIndexLeZ : exists_balanced_address_split t + 2 ≤ p := by
    have hPowSevenLePowTwenty : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.hundred_le_lam]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (exists_balanced_address_split t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hLBound, hRadiusLower, hRadiusUpper, hD0, hDiffAux, hD, hw1, hIndexLeZ⟩

end harmonicLevelEstimate

open harmonicLevelEstimate in
theorem normalized_average_distance : harmonicLevelEstimate := by
  intro hT hH stepCount hSectionProperties hPairing p _ _ baseAmbient n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hLBound, hRadiusLower, hRadiusUpper, hD0, hDiffAux, hD, hw1, hIndexLeZ⟩ := scale_transfer_props hR hj
  have htPos : (0 : ℝ) < t := by linarith [hR.hundred_le_lam]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := lineNorm η l j with hν
  have hNuSq : 2 ≤ ν := by nlinarith
  set q := joinedRays S.T j E₁ E₂ with hq
  have hSection := (hSectionProperties S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR hNuSq hSection
  have hThreeDiv : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := norm_le_norm_add_dist (q σ) (γ σ)
    rw [(hSection σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (exists_balanced_address_split t + 2) → S.W.M.F := fun v => exists_rounded_average v • q (branchSpace _ v) with ha
  have hCoordZero : ∀ v, (a v).mean2 = 0 := fun v => by
    simp only [ha]
    rw [Filtration2.degree_smul, (hSection _).2.1, mul_zero]
  have hMarginLower : ∀ v : Fin (exists_balanced_address_split t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (branchSpace _ v)) := by
    intro v
    have hGammaAtBranch := hγ (branchSpace _ v)
    have hqv := (hSection (branchSpace _ v)).1
    simp only [ha, exists_rounded_average]
    split_ifs with hWitness
    · rw [one_smul, dist_comm]
      linarith [hGammaAtBranch.2.1]
    · have hh := hH (γ (branchSpace _ v)) (q (branchSpace _ v)) (3 / t) ν (by rw [dist_comm]; exact hGammaAtBranch.2.1) (by linarith)
        (by rw [hGammaAtBranch.1]; linarith)
      rw [hqv, hGammaAtBranch.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), hThreeDiv]
        nlinarith
      linarith
  have hsum : (2 + (exists_balanced_address_split t : ℝ) / 2) * ν - ((exists_balanced_address_split t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (branchSpace _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => hMarginLower v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := stepCount a (ν / 2) σ hIndexLeZ fun v hWitness => by
    simp only [ha, exists_rounded_average, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [normOf_smul, (hSection _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, exists_rounded_average, branchSpace]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with hVDef
  obtain ⟨hPairingLeft, hPairingRight⟩ := hPairing S σ hR.par hF hj hE
  have hNormBound : norm2 V ≤ 2 * ν := norm_box_le_add _ _ (by linarith) (hSection 0).1 (hSection (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = hDataZ p (branchSpace (exists_balanced_address_split t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hNormStep : norm2 h ≤ (2 + (exists_balanced_address_split t : ℝ) / 2) * ν := by
    have := norm_le_norm_add_dist h V
    linarith
  have hIq : pairing2 h (γ σ) - pairing2 h (q σ) ≤ norm2 h * (3 * t⁻¹) :=
    (inner_sub_le_norm_mul_dist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (hThreeDiv ▸ (hγ σ).2.1) (normOf_nonneg h))
  have hGammaAtA := (hγ σ).2.2 a hCoordZero
  rw [← hh] at hGammaAtA
  have hip := weighted_pairing_lower_bound hu0 hu1 hK hM3 hM hRadiusLower hRadiusUpper hD0 hD hμ hsum hGammaAtA hIq hNormStep
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (exists_balanced_address_split t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (exists_balanced_address_split t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have hLayoutSizeEq : total_layout_size_le t = W + 2 := by rw [hW, total_layout_size_le, add_comm]
  have hA := dist_sq_smul_box_le h (q σ) V W
  rw [(hSection σ).1, hPairingLeft, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((exists_balanced_address_split t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (exists_balanced_address_split t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((exists_balanced_address_split t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have e3 := mul_le_mul_of_nonneg_left hDiffAux (show 0 ≤ (exists_balanced_address_split t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [hPairingRight]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hLayoutSizePos : (0 : ℝ) < total_layout_size_le t := by rw [hLayoutSizeEq]; push_cast; positivity
  have hLayoutSizeCastEq : ((total_layout_size_le t : ℝ≥0) : ℝ) = 2 + (exists_balanced_address_split t : ℝ) / 2 := by rw [hLayoutSizeEq]; push_cast; rw [hWr]; ring
  have hdist : dist h (total_layout_size_le t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [hLayoutSizeEq, ← smul_box_smul_same]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_box_eq_of_compatible (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((total_layout_size_le t)⁻¹ • h) (q σ) = ((total_layout_size_le t)⁻¹ : ℝ≥0) * dist h (total_layout_size_le t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hLayoutSizePos).ne' (q σ)]
        rw [MetricCone.dist_smul_smul]
    _ ≤ ((total_layout_size_le t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (inductionError t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, hLayoutSizeCastEq, inductionError]
        exact normalized_error_sum_bound htPos rfl hKu (by positivity) hLBound hA' hB

end ArithmeticCore.E.PrimeLifting
