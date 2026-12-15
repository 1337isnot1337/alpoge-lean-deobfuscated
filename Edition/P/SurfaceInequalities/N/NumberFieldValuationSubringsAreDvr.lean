/- Reading edition
Shows every algebraic integer lies in any valuation subring of a number field, and deduces
that proper valuation subrings are discrete valuation rings with finite residue fields.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace dvr_finite_residue

theorem ring_of_integers_mem_valuation_subring {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (x : 𝓞 F) :
    (x : F) ∈ O := by
  have h : IsIntegral O (x : F) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

def toCoordPolynomial {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) : 𝓞 F →+* O where
  toFun x := ⟨x, ring_of_integers_mem_valuation_subring O x⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem inv_mem_of_not_mem_maximal_ideal {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (s : 𝓞 F)
    (hs : toCoordPolynomial O s ∉ IsLocalRing.maximalIdeal O) : (s : F)⁻¹ ∈ O := by
  have hu : IsUnit (toCoordPolynomial O s) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨u, hu⟩ := hu
  have h1 : (s : F) * (((u⁻¹ : Oˣ) : O) : F) = 1 := by
    have h2 := congrArg (fun z : O => (z : F)) u.mul_inv
    simp only [hu] at h2
    simpa [toCoordPolynomial] using h2
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Oˣ) : O).2

open IsDedekindDomain in
theorem dvr_and_finite_residue_field (F : Type) [Field F] [NumberField F] (O : ValuationSubring F) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have hpb : (IsLocalRing.maximalIdeal O).comap (toCoordPolynomial O) ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have hb' : toCoordPolynomial O b ∉ IsLocalRing.maximalIdeal O := by
      intro h
      have hmem : b ∈ (IsLocalRing.maximalIdeal O).comap (toCoordPolynomial O) := h
      rw [hbot, Ideal.mem_bot] at hmem
      exact nonZeroDivisors.ne_zero hb hmem
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (ring_of_integers_mem_valuation_subring O a) (inv_mem_of_not_mem_maximal_ideal O b hb')
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨(IsLocalRing.maximalIdeal O).comap (toCoordPolynomial O), inferInstance, hpb⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime F v ≤ O := by
    rintro x ⟨a, s, hs, rfl⟩
    exact O.mul_mem _ _ (ring_of_integers_mem_valuation_subring O a) (inv_mem_of_not_mem_maximal_ideal O s hs)
  have hValEq := ValuationSubring.eq_of_le_of_ne_top _ hle hO
  have key : IsDiscreteValuationRing (HeightOneSpectrum.valuationSubringAtPrime F v) ∧
      Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)) := by
    have := v.isMaximal
    have : IsLocalization.AtPrime (HeightOneSpectrum.valuationSubringAtPrime F v) v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField F v.asIdeal.primeCompl _
    refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _, ?_⟩
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv
  rw [← hValEq]
  exact key

end dvr_finite_residue

theorem dvr_finite_residue : DvrFiniteResidueStatement := by
  intro F _ _ O hO
  exact dvr_finite_residue.dvr_and_finite_residue_field F O hO

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
