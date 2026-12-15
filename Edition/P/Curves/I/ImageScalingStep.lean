/- Reading edition
Proves the image scaling step by extracting a nonnegative valuation-like function and unit
data from section value hypotheses and comparing scaled values at a field point.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem image_scaling_step : ImageScalingStep := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, hPhiSpec⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, hiBound⟩, ⟨hr0, hInvJNonneg, hj0⟩⟩ := hP (pointImage p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨hbNe, v, hvSpec2⟩ := hb
  obtain ⟨idxA, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨idxB, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact hbNe (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have hNonzeroDiv : ∀ f z, HasValueAt p f z → z ≠ 0 → IsUnitAt2 (pointImage p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (hPhiSpec ⟨f, h⟩).1 hz
  have hMemLocalRing : ∀ f z, HasValueAt p f z → f ∈ localRing2 (pointImage p) := fun f z hf => ((hφ f z).1 hf).1
  have hDiagA := hNonzeroDiv _ _ (hu idxA) hi1
  have hDiagB := hNonzeroDiv _ _ (hvSpec2 idxB) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul hiBound.1
  have hSiNe : s i0 ≠ 0 := right_ne_zero_of_mul hiBound.1
  have hcPowNe : c (pointImage p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have hrNe : r hInvJNonneg ≠ 0 := right_ne_zero_of_mul hj0.1
  have huNe : u ≠ 0 := left_ne_zero_of_mul hDiagA.1
  have hSjNe : s idxA ≠ 0 := right_ne_zero_of_mul hDiagA.1
  have hvNe : v ≠ 0 := left_ne_zero_of_mul hDiagB.1
  have hRiNe : r idxB ≠ 0 := right_ne_zero_of_mul hDiagB.1
  set w := u * c (pointImage p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (pointImage p) ^ k * r idxB) * (v * r idxB)⁻¹ := by
    rw [hw]; field_simp
  have hwInvEq : w⁻¹ = (v * r hInvJNonneg) * (u0 * c (pointImage p) ^ k * r hInvJNonneg)⁻¹ * (u0 * s idxA) * (u * s idxA)⁻¹ := by
    rw [hw]; field_simp
  have hwMem : w ∈ localRing2 (pointImage p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (hMemLocalRing _ _ (hu i0)) hiBound.2.2) (hr0 idxB)) hDiagB.2.2
  have hwI : w⁻¹ ∈ localRing2 (pointImage p) := by
    rw [hwInvEq]
    exact mul_mem (mul_mem (mul_mem (hMemLocalRing _ _ (hvSpec2 hInvJNonneg)) hj0.2.2) (hs0 idxA)) hDiagA.2.2
  have hwProp : IsUnitAt2 (pointImage p) w := ⟨div_ne_zero (mul_ne_zero huNe hcPowNe) hvNe, hwMem, hwI⟩
  have hω : φ ⟨w, hwMem⟩ ≠ 0 := (hPhiSpec ⟨w, hwMem⟩).2 hwProp
  refine ⟨(φ ⟨w, hwMem⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨preimageG, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨hAlphaReal, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨preimageU, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨preimageV, hbe⟩ := (hφ _ _).1 (hvSpec2 j)
  rw [← hae, ← hbe]
  have hPowCancel : (c (pointImage p) ^ k) ^ m * (η / c (pointImage p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (pointImage p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact hcPowNe (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have hPowExpand : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (pointImage p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (pointImage p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (pointImage p) ^ k) ^ m * (η / c (pointImage p) ^ m) ^ k) * G := by
          rw [hPowCancel]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (pointImage p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem preimageU m⟩ : localRing2 (pointImage p)) =
      ⟨w, hwMem⟩ ^ m * (⟨v * r j, preimageV⟩ ^ m * ⟨η / c (pointImage p) ^ m, hAlphaReal⟩ ^ k * ⟨G, preimageG⟩) :=
    Subtype.ext (by simpa using hPowExpand)
  have hMapSub := congrArg φ hsub
  simp only [map_mul, map_pow] at hMapSub
  have hMapPow : φ ⟨(u * s i) ^ m, pow_mem preimageU m⟩ = φ ⟨u * s i, preimageU⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [hMapPow] at hMapSub
  rw [hMapSub]
  field_simp

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
