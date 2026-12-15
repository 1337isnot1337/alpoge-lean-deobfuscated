/- Reading edition
Combines group-theoretic facts, Hecke continuation, the Dedekind functional equation,
Galois character realization, a zero-free region and correlation bounds to derive the
Artin Riemann hypothesis, meromorphy and holomorphy statements.
-/

module

public import P.Zeta.A.ArtinLFunctionStatements
public import P.Zeta.A.ArtinInflationAndRiemannInputs
public import P.Zeta.A.ArtinRiemannHypothesisStatements
public import P.Zeta.I.InducedCharacterCombinations
public import P.Zeta.I.InverseGammaFactorProperties
public import P.Zeta.I.InducedRestrictedCharacter
public import P.Zeta.C.CommonGaloisOverfieldOfNumberFields
public import P.Zeta.I.InductionFromGaloisFixingSubgroups
public import P.Zeta.A.ArtinEulerProductIdentity
public import P.Zeta.L.LocalFactorExistence
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.F.FrobeniusAverageTowerLift
public import P.Zeta.C.CriticalLineOrderPositivity
public import P.ZeroEstimates.S.SplitPrimeFrobeniusCounting

@[expose] public section

namespace ZetaTheory

open NumberField

noncomputable section

theorem artinRH_of_inputs (hG : characterTheoryInputs) (hH : heckeAnalyticContinuation) (hDataZ : dedekindZetaFunctionalEquation) (hR : galoisCharacterRealization)
    (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinRiemannHypothesis := by
  obtain ⟨hB, hPD, hConst, hPIn, hMI, hMainBound, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := GaloisInduction.exists_galois_extension_over_rat_and_base K L
  obtain ⟨W, _, _, _, ρ', hRestrict, hdim⟩ := GaloisInduction.exists_induced_rep_same_invariants (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, hCharacterDecomp⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, inducedRestrictedCharacter M ρ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g := fun g => by
    rw [← hRestrict g, hCharacterDecomp g]
  have hpos : isPositivityCompatible (inducedRestrictedCharacter M ρ) := fun θ hθ => by
    have h := hPD Gal(M/ℚ) W ρ' θ hθ
    simp_rw [hRestrict] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, inducedRestrictedCharacter M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← hMainBound Gal(M/ℚ) W ρ']
    simp_rw [hRestrict]
  have hE : ∀ D : LogDerivDecomposition (ZeroEstimates.frobeniusShare M), ∑ σ, D.weightedZeroMultiplicity 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.weightedZeroMultiplicity γ σ).re) → ∀ γ : ℝ, isPositiveType (D.weightedZeroMultiplicity γ) :=
    fun D h0 _ γ => D.zero_order_pos_semidef (hQ M ⟨D⟩) (ZeroEstimates.frobeniusShare_isShare M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := AuxiliaryInterpolation.exists_entire_factor_zeros_on_half_line hH hR hDataZ hERHInput hPIn hConst hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := LocalFactors.hasProd_inv_euler_factors_eq_exp ρ P hP hs
  rwa [logL_inflation_compat (M := M) ρ hs, hfe s hs] at h

theorem artinMeromorphy_of_inputs (hG : characterTheoryInputs) (hH : heckeAnalyticContinuation) (hDataZ : dedekindZetaFunctionalEquation)
    (hR : galoisCharacterRealization) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinMeromorphyStatement := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => LocalFactors.exists_local_factor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := artinRH_of_inputs hG hH hDataZ hR hERHInput hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem artinHolomorphy_of_inputs (hG : characterTheoryInputs) (hH : heckeAnalyticContinuation) (hDataZ : dedekindZetaFunctionalEquation)
    (hR : galoisCharacterRealization) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinHolomorphyStatement := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => LocalFactors.exists_local_factor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := artinRH_of_inputs hG hH hDataZ hR hERHInput hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end ZetaTheory
