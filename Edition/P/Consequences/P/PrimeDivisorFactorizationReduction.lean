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
  intro hIter hAuxLemma M p f a hp hf hCoeffSpec hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := hAuxLemma M p f a 0 hp hf hCoeffSpec (by simpa using hap)
  by_cases hpDvdN : p ∣ N
  · obtain ⟨K, rfl⟩ := hpDvdN
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpDvdN)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have hBeta00 : β 0 0 = 1 := rfl
  have hBeta10 : β 1 0 = -N := rfl
  have hPDvdBeta11 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have hNDvdBeta10 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [hBeta10]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] diagOneP p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have hfInvariant : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hgInvariant : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := conj_gamma0_entries_dvd β hNDvdBeta10 hPDvdBeta11 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, slash_diag_invariant_of_entry_dvd _ hfInvariant h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact sum_slash_diag_translates_eq_zero hp f a hf hap
  have hSlashResult := hIter N p g β hp hBeta00 hBeta10 hPDvdBeta11 hgInvariant
  simp only [hsum, add_zero] at hSlashResult
  have hgSlashBeta : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have hBetaMem : β ∈ Gamma0 N := by
    rw [Gamma0_mem, hBeta10]
    simp
  have hTMem : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← hgSlashBeta, SlashAction.slash_mul]
      _ = g := hSlashResult _ (Subgroup.mul_mem _ hBetaMem hTMem)
      _ = h := by rw [← hgSlashBeta, hSlashResult _ hBetaMem]
  exact hCoeffSpec (coeff_one_eq_zero_of_diag_slash_T_invariant hp f a hf hT)

end ArithmeticResults
