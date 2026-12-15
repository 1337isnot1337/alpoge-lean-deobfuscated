/- Reading edition
Defines the Gauss norm of a multivariate polynomial as its maximal coefficient valuation,
proves multiplicativity and the ultrametric inequality, and packages it as a valuation
used to extend valuations.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.G.GaussNormMultiplicativity

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal
open ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart

namespace GaussValuationExtension

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def auxiliaryValue2 (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem coeff_le_gaussNorm (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ auxiliaryValue2 u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem hasGaussNorm_coe (P : MvPolynomial (Fin g) E) :
    hasGaussNorm u (P : MvPowerSeries (Fin g) E) (auxiliaryValue2 u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact coeff_le_gaussNorm u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [auxiliaryValue2]⟩

theorem hasGaussNorm_unique {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : hasGaussNorm u G a)
    (hb : hasGaussNorm u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem gaussNorm_mul_poly (P Q : MvPolynomial (Fin g) E) : auxiliaryValue2 u (P * Q) = auxiliaryValue2 u P * auxiliaryValue2 u Q := by
  have h1 := hasGaussNorm_coe u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact hasGaussNorm_unique u h1 (gaussNorm_mul2 E ℝ≥0 g u _ _ _ _ (hasGaussNorm_coe u P) (hasGaussNorm_coe u Q))

theorem gaussNorm_add_le (P Q : MvPolynomial (Fin g) E) : auxiliaryValue2 u (P + Q) ≤ max (auxiliaryValue2 u P) (auxiliaryValue2 u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (coeff_le_gaussNorm u P d) (coeff_le_gaussNorm u Q d))

theorem eq_zero_of_gaussNorm_eq_zero {P : MvPolynomial (Fin g) E} (h : auxiliaryValue2 u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := coeff_le_gaussNorm u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def gaussValuation3 : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := auxiliaryValue2 u
  map_zero' := by simp [auxiliaryValue2]
  map_one' := by
    classical
    rw [auxiliaryValue2, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := gaussNorm_mul_poly u
  map_add_le_max' := gaussNorm_add_le u

end GaussValuationExtension

open GaussValuationExtension in
public theorem gauss_extension_proof : placeLiftStatement := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := gaussValuation3 u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (eq_zero_of_gaussNorm_eq_zero u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end ArithmeticCore.AbelianHeights2.Dual
