/- Reading edition
Derives a torsion height bound from discriminant estimates, using an eightfold genus
degree estimate and coordinate step relations to bound levels and constants.
-/

module

public import P.AbelianHeights.T.TorsionFieldDiscriminantHeight

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module Height FaltingsHeightBounds

theorem torsion_height_from_discriminant : TorsionHeightFromDiscriminant := by
  intro M₁ C₁ D hDSpec hT hA hB g n
  obtain ⟨hM₁, hTSpec⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have hEightDvd : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX hGood hUBound
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, hLocalAux, hfac, hBounds⟩ :=
    hA g M hM hEightDvd d K X S σ U t u hK hX hGood hUBound
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hLocalAux, hfac, ?_⟩
  have hθ := hTSpec M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK hLocalAux S hBounds
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set coeffSeq : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with hThetaSpec15
  have hRatioLe : coeffSeq (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), coeffSeq k := by
    have b : coeffSeq (finrank ℚ L) / finrank ℚ L ≤ coeffSeq (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) hFinrankOne
    have c : coeffSeq (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), coeffSeq k :=
      Finset.single_le_sum (f := coeffSeq) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hLocalAux))
    linarith
  have hCoeffNonneg : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have hHeightLe : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        coeffSeq (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [hThetaSpec15] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc hCoeffNonneg
  unfold torsionHeightConstant
  simp only [hThetaSpec15] at hRatioLe hHeightLe
  nlinarith

end ArithmeticCore.AbelianHeights2
