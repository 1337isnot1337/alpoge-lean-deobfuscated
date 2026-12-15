/- Reading edition
Shows that small box coefficients yield monic pole basis elements satisfying pair
relations with integral, mostly small coefficients, and uses this to establish residue
powers of small coordinates.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements
import P.GeometricBounds.C.CommonRootOfMonicPoleFamily
import P.GeometricBounds.M.MonicPoleBasisPullbackFacts
import P.GeometricBounds.R.ResidueReductionOfPoleFamilies
import P.GeometricBounds.S.SmallCoefficientMonicRelations
import P.GeometricBounds.I.IntegralityOfPoleFamilyCoefficients

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open LaurentFiltrations

private lemma exists_monic_pair_relations_small_coeffs (cells : CellDecomposition) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : SaturatedFiltration O g)
    (D' : SaturatedFiltration L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.IsStandard) (hN : D'.MatchedGenerated) (hiso : (D.map O.subtype).EquivariantBasisChanges D' 1 Φ)
    (hdisc : ∀ p ∈ scalingBox g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ IsMonicPole j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        IsMonicPairRelation j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have hRangeBound : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (BasisPullbackFacts.exists_common_monic_pair_relation cells D' hg hD' Ψ j h) else 0
  have hStepSpec6 : ∀ j (h : 2 * g ≤ j), IsMonicPairRelation j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      IsMonicPairRelation j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (BasisPullbackFacts.exists_common_monic_pair_relation cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := BasisPullbackFacts.automorphism_mem_frame cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := hStepSpec6 j hj.1
    obtain ⟨hjLower, hjUpper⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hjLower, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have hRelation := SmallCoefficientRelations.relation_coeffs_small cells.order_zero_constant_coeff.base2 cells.order_zero_constant_coeff.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (BasisPullbackFacts.automorphism_mem_frame cells O D D' Φ hD' hiso j hjLower).1
      (BasisPullbackFacts.automorphism_mem_frame cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (BasisPullbackFacts.basis_coeffs_mem_valuation_ring cells O D' hg hs hD' hN hdisc j hj1)
      (BasisPullbackFacts.basis_coeffs_mem_valuation_ring cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => hRangeBound j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => hRangeBound (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, hRelation.1, hRelation.2⟩

theorem residue_powers_of_small_coordinates : ResiduePowersOfApproximationAndGaussian := by
  intro cells hFieldInput3 hCellRel L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := exists_monic_pair_relations_small_coeffs cells O D D' Φ hg hs hD' hN hiso hdisc
  have hMainApp := IntegralBasisCoefficients.all_basis_coeffs_integral O D (fun j => Φ.symm (D'.f j)) F cells hFieldInput3 hCellRel hg hs hD hY hF
  obtain ⟨Z, hZSpec, hrel⟩ := ResidueReduction.exists_digit_expansion O cells D hD (fun j => Φ.symm (D'.f j)) hY hMainApp F hF
  exact CommonRootExtraction.exists_uniformizer_powers_mem _ (ResidueReduction.residue_nat_cast_ne_zero_of_le O hs) Z hZSpec hrel

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
