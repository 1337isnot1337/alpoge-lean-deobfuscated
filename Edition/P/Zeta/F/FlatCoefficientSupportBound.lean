/- Reading edition
Shows that a nonzero flattened coefficient forces the corresponding index parameter to be
at most a0 under the stated family hypotheses.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.L.LogarithmicBlockProfileApproximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.FlatCoefficientSupport

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index_bound_of_flat_ne_zero {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).AdmissibleSplitting Support2.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat Support2.a₀ (S k) τ j ≠ 0) : (R.L' p).bandScale j ≤ Support2.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hN := E.hFiberCondition
  have ha0 : 0 < Support2.a₀ := h.haZeroPos2
  set μ := E.bandScale j * Real.exp E.bandWidth with hμ
  have hMuMem : μ ∈ E.bandSet j := LogBlockApproximation.right_endpoint_mem_block E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (Support2.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (Support2.a₀ / ν))) '' E.bandSet j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (Support2.a₀ / ν))) '' E.bandSet j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (Support2.a₀ / ν))) '' E.bandSet j) ≤ S k τ (Real.log (Support2.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, hMuMem, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have hExpNegLogEqMu : Support2.a₀ * Real.exp (-Real.log (Support2.a₀ / μ)) = μ := by
    have haZeroNeZero : Support2.a₀ ≠ 0 := ha0.ne'
    have hMuNeZero : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [hExpNegLogEqMu] at hsupp
  have hk : j + 1 ≤ E.index7 - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.bandWidth) ≤ Real.exp (((E.index7 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.bandWidth) ≤
          E.g.β * Real.exp (((E.index7 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.bandWidth = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.index7 - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have hLeOfMulEta := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.index7 - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have hjLeUpper : (j : ℝ) ≤ (E.index7 : ℝ) - 1 - E.m₁ := by
    have hSuccAddMLeBound : j + 1 + E.m₁ ≤ E.index7 := by omega
    have hSuccAddMLeBoundReal : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.index7 := by exact_mod_cast hSuccAddMLeBound
    push_cast at hSuccAddMLeBoundReal
    linarith
  have hNOneNonneg : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hBetaEq : E.g.β = R.β := R.hPlanBetaEq p.1 p.2
  have hmono : E.bandScale j ≤ E.g.β * Real.exp (((E.index7 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjLeUpper hNOneNonneg) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.index7 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < Support2.h * Support2.x := by
    rw [hBetaEq]
    exact R.hPrevExpLt p.1 p.2
  have ha : Support2.a₀ = Support2.h * Support2.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end ZetaTheory.FlatCoefficientSupport
