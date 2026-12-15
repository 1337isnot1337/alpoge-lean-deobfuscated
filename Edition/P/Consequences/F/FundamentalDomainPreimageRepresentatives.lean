/- Reading edition
Shows that k distinct Γ0(M)-inequivalent Eichler-integral preimages of w modulo the period
lattice can be represented by coset representatives acting on points of the standard
fundamental domain.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem exists_fd_reps_of_distinct_period_preimages {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hP : hasScaledLatticePeriods (Gamma0 M) a c L) (hw : hasDistinctPeriodPreimages M a c L k w) :
    ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ), (∀ i, ρ i ∈ ModularGroup.fd) ∧
      (∀ i, c * eichlerIntegral a ((q i).out⁻¹ • ρ i) - w ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j := by
  obtain ⟨τ, hTau8, hTauInjective⟩ := hw
  choose g hg using fun i => ModularGroup.exists_smul_mem_fd (τ i)
  set q : Fin k → SL(2, ℤ) ⧸ Gamma0 M := fun i => (g i : SL(2, ℤ) ⧸ Gamma0 M)
  have hmem : ∀ i, (q i).out⁻¹ * g i ∈ Gamma0 M := fun i =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (q i))
  have hPoint4 : ∀ i, (q i).out⁻¹ • (g i • τ i) = ((q i).out⁻¹ * g i) • τ i := fun i =>
    (mul_smul _ _ _).symm
  refine ⟨q, fun i => g i • τ i, hg, fun i => ?_, fun i j γ hγ hij => ?_⟩
  · rw [hPoint4 i]
    have h1 := hP _ (hmem i) (τ i)
    have h2 := hTau8 i
    have : (c : ℂ) * eichlerIntegral a (((q i).out⁻¹ * g i) • τ i) - w =
        c * (eichlerIntegral a (((q i).out⁻¹ * g i) • τ i) - eichlerIntegral a (τ i)) + (c * eichlerIntegral a (τ i) - w) := by
      ring
    rw [this]
    exact Submodule.add_mem _ h1 h2
  · simp only [hPoint4] at hij
    rw [← mul_smul] at hij
    apply hTauInjective i j (((q j).out⁻¹ * g j)⁻¹ * (γ * ((q i).out⁻¹ * g i)))
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem j)) (Subgroup.mul_mem _ hγ (hmem i))
    · rw [mul_smul, hij, ← mul_smul, inv_mul_cancel, one_smul]

end ArithmeticResults
