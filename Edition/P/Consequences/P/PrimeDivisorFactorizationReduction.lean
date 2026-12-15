/- Reading edition
Combines two auxiliary hypotheses by first deriving that the prime divides M and then
substituting the resulting factorization of M.
-/

module
public import P.Consequences.C.ConjugateGammaZeroEntryDivisibility
public import P.Consequences.D.DiagonalSlashLevelInvariance
public import P.Consequences.V.VanishingHeckeTraceOfCoefficients
public import P.Consequences.C.CuspFormFirstCoefficientVanishing

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem reduction_of_prime_dvd_factorization : SquareDivisibilityOfTrace := by
  intro hTRpow hPrime2 M p f a hp hf hA7 hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := hPrime2 M p f a 0 hp hf hA7 (by simpa using hap)
  by_cases hNotDvd : p ∣ N
  · obtain ⟨K, rfl⟩ := hNotDvd
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hNotDvd)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have hBeta : β 0 0 = 1 := rfl
  have hBetaLe : β 1 0 = -N := rfl
  have hBetaP : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have hPowMem7 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [hBetaLe]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] diagOneP p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have hInvSize3 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hInv2 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := conj_gamma0_entries_dvd β hPowMem7 hBetaP hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, slash_diag_invariant_of_entry_dvd _ hInvSize3 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact sum_slash_diag_translates_eq_zero hp f a hf hap
  have hEstimate51 := hTRpow N p g β hp hBeta hBetaLe hBetaP hInv2
  simp only [hsum, add_zero] at hEstimate51
  have hSlash : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have hBetaMem10 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, hBetaLe]
    simp
  have hMemT : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← hSlash, SlashAction.slash_mul]
      _ = g := hEstimate51 _ (Subgroup.mul_mem _ hBetaMem10 hMemT)
      _ = h := by rw [← hSlash, hEstimate51 _ hBetaMem10]
  exact hA7 (coeff_one_eq_zero_of_diag_slash_T_invariant hp f a hf hT)

end ArithmeticResults
