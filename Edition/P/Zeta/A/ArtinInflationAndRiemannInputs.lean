/- Reading edition
For Re s > 1, proves that inflating a character and inducing to the rationals preserves its logarithmic Artin series. Derives
an Artin factorization with zero restrictions and the internal extended Riemann hypothesis from the stated analytic inputs.
-/

module

public import P.Zeta.A.ArtinLFunctionStatements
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

@[expose] public section

namespace ZetaTheory

open NumberField

noncomputable section

theorem logL_inflation_compat {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    artinLogSeries (representationTrace ρ) s = artinLogSeries (K := ℚ) (inducedRestrictedCharacter M ρ) s := by
  unfold inducedRestrictedCharacter
  rw [LocalFactors.series_induction_eq _ hs]
  unfold artinLogSeries artinLogTerm
  congr 1
  funext vj
  rw [LocalFactors.averageFrobeniusValue_tower_lift (representationTrace ρ) vj.1 (vj.2 + 1) (by omega)]

theorem artin_factorization_of_inputs (hG : characterTheoryInputs) (hH : heckeAnalyticContinuation) (hDataZ : dedekindZetaFunctionalEquation)
    (hR : galoisCharacterRealization) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : artinRiemannFactoredStatement := by
  obtain ⟨hB, -, -, hGCond, hMI, hGExtra, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := GaloisInduction.exists_galois_extension_over_rat_and_base K L
  obtain ⟨W, _, _, _, ρ', hRestrict, hdim⟩ := GaloisInduction.exists_induced_rep_same_invariants (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, inducedRestrictedCharacter M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← hGExtra Gal(M/ℚ) W ρ']
    simp_rw [hRestrict]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ gammaExp shiftedGammaExp : ℕ,
      (inducedRestrictedCharacter M ρ 1 + inducedRestrictedCharacter M ρ τ) / 2 = gammaExp ∧
      (inducedRestrictedCharacter M ρ 1 - inducedRestrictedCharacter M ρ τ) / 2 = shiftedGammaExp ∧ Module.finrank ℂ ρ.invariants ≤ gammaExp := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← hRestrict, ← hRestrict, h1, h2]
      ring
    · rw [← hRestrict, ← hRestrict, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := GaloisInduction.induced_char_eq_of_finrank_one (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, hSupport23, hfz, hfe, hg1⟩ :=
      AuxiliaryInterpolation.exists_quotient_of_induced_character_sum hH hR hDataZ hERHInput hGCond hMI (ι := Unit) (fun _ => fixingSubgroup3 K M) (fun _ => ψ)
        (fun _ => 1) (inducedRestrictedCharacter M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, hSupport23, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := LocalFactors.hasProd_inv_euler_factors_eq_exp ρ P hP hs
    rwa [logL_inflation_compat (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, hRepEq⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, inducedRestrictedCharacter M ρ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g := fun g => by
      rw [← hRestrict g, hRepEq g]
    obtain ⟨f, g, hf, hg, hg0, hSupport23, hfz, hfe, -⟩ :=
      AuxiliaryInterpolation.exists_quotient_of_induced_character_sum hH hR hDataZ hERHInput hGCond hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, hSupport23, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := LocalFactors.hasProd_inv_euler_factors_eq_exp ρ P hP hs
    rwa [logL_inflation_compat (M := M) ρ hs, hfe s hs] at h

theorem internal_erh_of_inputs (hDataZ : dedekindZetaFunctionalEquation) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  AuxiliaryInterpolation.erh_of_functional_equation_and_zero_free_half_plane hDataZ hERHInput

end

end ZetaTheory
