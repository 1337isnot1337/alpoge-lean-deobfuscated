/- Reading edition
Proves that for a suitable valuation subring above a number field place, a nonzero
polynomial evaluated at the coordinates has the valuation of its dominant coefficient, a
Gauss norm property.
-/

module
public import P.AbelianHeights.G.GaussValuationAndResidueStatements
public import P.AbelianHeights.P.PlaceOrderValuationLemmas

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite.gaussValuationHenselData
open NumberField IsDedekindDomain

theorem gauss_valuation_eval_eq_max_coeff : GaussValuationEval := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have hCoeffEq : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have hValPos : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have hValLeOne : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [hCoeffEq, map_mul, map_inv₀, inv_mul_le_iff₀ hValPos, mul_one]
    exact hle d'
  have hCoeffOne : P'.coeff d = 1 := by rw [hCoeffEq, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 hValLeOne
  obtain ⟨l, hl, hlSpec⟩ := DifferentialFormIntegrality.exists_prime_valuation_lt_one w
  have hlNeZero : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hlValPos : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hlNeZero)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra hNonzero
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) hNonzero
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) hlNeZero hlSpec _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have hAevalMem : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have hPowCoeffLt : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 hAevalMem d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hlValPos, mul_one] at h
      exact lt_of_le_of_lt h hlSpec
    set A := (w.valuation L).valuationSubring with hA
    have hCoeffMem : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (hValLeOne d')
    let integralPoly : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', hCoeffMem d'⟩
    have hCoeffCast : ∀ d', ((integralPoly.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [integralPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have hMapEq : MvPolynomial.map A.subtype integralPoly = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact hCoeffCast d'
    have hValLtOneIff2 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (integralPoly ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((integralPoly ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← hValLtOneIff2]
      have h := hPowCoeffLt d'
      rwa [← hMapEq, ← map_pow, MvPolynomial.coeff_map] at h
    have hResidueNeZero : MvPolynomial.map (IsLocalRing.residue A) integralPoly ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : integralPoly.coeff d = 1 := Subtype.ext (by rw [hCoeffCast, hCoeffOne]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact hResidueNeZero (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have hPFactor : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [hPFactor]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite.gaussValuationHenselData
