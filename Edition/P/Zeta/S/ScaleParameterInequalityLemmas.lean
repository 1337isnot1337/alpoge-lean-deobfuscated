/- Reading edition
Elementary real inequalities about a large scale parameter T, monotonicity of a
filtered-shift predicate in its offset, and an error bound for coordinate reductions of
lifted additive families.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.AsymptoticModulusStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.StackingParameterChoice

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams
open AuxiliaryTheory.PrimeCoordinates.Locality

theorem filtered_shifted_mono_offset {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R o o' : ℝ}
    (h : HasUniformBoundedApproximation y R o) (ho : o ≤ o') : HasUniformBoundedApproximation y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem two_le_T_rpow_inv2000 {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have hTLarge : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) hTLarge (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem add_le_T_rpow_inv100 {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hRpowEq : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]; norm_num
  have hx2 := two_le_T_rpow_inv2000 hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTNonneg _
  have hTwoLeRpow : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have hTwoRpowLe : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right hTwoLeRpow hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [hRpowEq]; linarith

theorem mul_le_of_const_le_bound {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (hCLe17 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right hCLe17 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem scaled_le_div_of_affine_bound {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (hCLe17 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right hCLe17 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem error_terms_le_combined_bound {ε e Λ κ errE2 E6 E8 t r₁ sq o deltaR m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : errE2 ≤ E8) (h6 : E6 ≤ E8) (ht : 1 / t ≤ E8) (hEEightNonneg : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ deltaR) (hm : 1 ≤ m) (hSqLe11 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + errE2 + 20 * (c * (sq * (o + deltaR)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * deltaR +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have hDivEq : 100 / t = 100 * (1 / t) := by ring
  have hCSqLe : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have hCDeltaLe : (20 * c) * (sq * deltaR) ≤ (20 * c + 200) * (deltaR * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hSqLe11 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have hR1Le : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have hE8Le : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right hEEightNonneg hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hTotalLe : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * deltaR +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (deltaR * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have hSumEq : ε + r₁ * e + r₁ * Λ * κ + errE2 + 20 * (c * (sq * (o + deltaR)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + errE2 + (20 * c) * (sq * o) + (20 * c) * (sq * deltaR) + 20 * E6 +
      100 * (1 / t) := by rw [hDivEq]; ring
  rw [hTotalLe, hSumEq]
  linarith

theorem coordinateSetoid_liftAdd_approx {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' sizeFactor5 q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero sizeFactor5]
    [NeZero q₁'] (hSizeLe18 : (segmentDegree β r : ℝ) + 2 * r ≤ sc.T)
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le liftAdd y Y ε) (hy : AsympMonotone y S Λ e)
    (hS : Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (sizeFactor5 : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (sizeFactor5 : ℝ) * sc.T ^ 4 ≤ q₁')
    (hLogBound28 : Real.log (∏ _x : GridParameters Φ β r, (q' : ℝ)) + Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : IntegralProjectivePoint)
    (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le liftAdd (coordinateSetoid v q' y) (coordinateSetoid v sizeFactor5 Y) (ε + e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S + PrimePowerApproximation.lowDigitSum sc 5) := by
  have hCountPosR : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by
    have : 0 < shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  have hOneLeCount : (1 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  have h1 := TransferCertificate.le_smul h (shiftedLevelCount β r : ℝ≥0)
  have h2 := TransferCertificate.asympMonotone_smul3 (shiftedLevelCount β r : ℝ≥0) hy
  have h3 := GradedFlag.pushed_le_of_le (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => sizeFactor5) hScaled8 v hWitness (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) hLogBound28 hnm
  have h4 := TransferCertificate.le_smul h3 ((shiftedLevelCount β r : ℝ≥0)⁻¹)
  unfold coordinateSetoid
  refine TransferCertificate.le_mono_error2 h4 ?_
  have hRpowNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith [hScaled8.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hCountPosR.ne', one_mul, one_mul, one_mul]
  have : ((shiftedLevelCount β r : ℝ))⁻¹ * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    calc ((shiftedLevelCount β r : ℝ))⁻¹ * PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 * PrimePowerApproximation.lowDigitSum sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hOneLeCount) hRpowNonneg
      _ = PrimePowerApproximation.lowDigitSum sc 5 := one_mul _
  linarith

end ZetaTheory.StackingParameterChoice
