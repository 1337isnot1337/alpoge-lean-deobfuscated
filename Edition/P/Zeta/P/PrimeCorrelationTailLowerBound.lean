/- Reading edition
Under a prime equidistribution error hypothesis, bounds prime correlation of a profile
plus tail from below by its truncated correlation plus a mass product, minus an
exponentially small error, and expands correlation primewise.
-/

module

public import P.Zeta.C.ComplementProfileBlocks
public import P.Zeta.P.PrimeShiftBilinearAdditivity
public import P.Zeta.P.PrimeShiftBilinearDiagonal
public import P.Zeta.P.PrimeShiftBilinearLowerBound
public import P.Zeta.P.PrimePowerPairingSupportAndSign

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem primeCorrelation_lower_bound_with_tail (sh : G → ℕ → ℝ) (hShiftLift2 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |primePowerSum sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (hLLe : l < L) (hDataZ : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (hRegular8 : ∀ τ, IsStepConstant η' (F τ))
    (hIndexJ : ∀ τ, jumpCount η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (hPLeN : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (hPairingEq : ∀ τ, IsStepConstant η' (P τ)) :
    primeShiftCorrelation sh K₀ l F + dampedMass l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      primeCorrelation sh K₀ Z (2 * L) (F + P) (F + P) := by
  have hLPos : 0 < L := lt_of_le_of_lt hl hLLe
  have hCastNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAbsFLeN : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], hPLeN τ u⟩
  rw [PrimeShiftBilinear.primeShiftBilinear_add_add sh K₀ Z (2 * L) hη F P F P hRegular8 hPairingEq hRegular8 hPairingEq hAbsFLeN hPb hAbsFLeN hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans hDataZ
  have hDoubleLEstimate := PrimeShiftBilinear.primeShiftBilinear_diag_eq_corr sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs hRegular8
  have hFormulaEstimate := PrimeShiftBilinear.primeShiftBilinear_lower_bound sh hShiftLift2 K₀ C hC hη hl hLLe hDataZ F P hF0 hFn hFs hRegular8 hIndexJ hP0 hPLeN hPs
    hPairingEq
  have hPFComparison := PrimeShiftBilinear.pairing_eq_zero_of_separated_support sh K₀ Z (2 * L) hLLe.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have hPEstimate := PrimeShiftBilinear.pairing_self_nonneg2 sh hShiftLift2 K₀ Z (2 * L) (by linarith) P hP0
  rw [hDoubleLEstimate, hPFComparison]
  linarith

theorem primeCorrelation_eq_singlePrime_sum (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    primeCorrelation sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * singlePrimeCorrelation p c Z U f := by
  simp only [primeCorrelation, singlePrimeCorrelation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end ZetaTheory
