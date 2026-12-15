/- Reading edition
Records imported facts that the theta ideal is prime, homogeneous and avoids the base
coordinate, and that relative Faltings heights of models are invariant under scaling and
equivalence, plus regular model existence.
-/

module
public import P.AbelianHeights.R.RelativeHeightInvarianceLemmas
public import P.AbelianHeights.G.GenericExtensionOfModelEvaluations
public import P.AbelianHeights.A.ArchimedeanSquaredNormScaling
public import P.AbelianHeights.C.CommonRingEnlargementOfModels
public import P.AbelianHeights.L.LogNormNonemptinessAfterBaseChange
public import P.AbelianHeights.F.FinitePlaceProductFormula
public import P.AbelianHeights.T.TopFormBaseChangeCompatibility
public import P.AbelianHeights.S.ScaledTopFormBaseChange
public import P.AbelianHeights.L.LogarithmicLatticeNormalForm
public import P.AbelianHeights.C.ComplexPolynomialZeroSetsAreNull
public import P.AbelianHeights.R.RelativeHeightFiniteSumFormula
public import P.AbelianHeights.A.ArchimedeanLogNormFormula
public import P.AbelianHeights.T.ThetaDifferentiableAlongLines
public import P.AbelianHeights.N.NonvanishingThetaBaseCoordinate
public import P.AbelianHeights.T.ThetaIdealHomogeneity
public import P.AbelianHeights.T.ThetaIdealPrimality

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain MvPolynomial

theorem thetaIdeal_isPrime : thetaIdealPrime :=
  theta_ideal_prime_of_differentiable theta_differentiable_line

theorem thetaIdeal_homogeneous : thetaIdealHomogeneous :=
  theta_ideal_homogeneous

theorem baseCoord_not_mem_thetaIdeal : baseCoordNotInIdeal :=
  base_coord_not_mem_ideal

theorem exists_theta_specialization2 {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
      isThetaRealization L i τ M F ρ :=
  exists_theta_specialization thetaIdeal_isPrime M L i τ hτ

theorem logNormSet_nonempty : logNormSetNonempty :=
  logNorm_nonempty_of_normal log_lattice_normal_form

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem relFaltingsHeight_smul2 (hs : finLogNormSmul) (m : ImportedTopFormModel L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.finLogNorm2).Finite)
    (hFinNormFinite : ∀ w, m.finLogNorm2 w ≠ ⊤ ∧ m.finLogNorm2 w ≠ ⊥) (hreg : m.Regular2) :
    (m.smul c hc).relFaltingsHeight2 = m.relFaltingsHeight2 :=
  relFaltingsHeight_smul rel_height_formula_holds arch_product_formula
    finite_product_formula arch_sq_norm_smul hs m c hc hfin hFinNormFinite hreg

theorem relFaltingsHeight_congr (hc : archSqNormOfTripleEq) (m m' : ImportedTopFormModel L K g)
    (hSameForm : m.representsSameForm m') : m.relFaltingsHeight2 = m'.relFaltingsHeight2 :=
  relFaltingsHeight_eq_of_same_form formIn_eq_of_triple_eq common_ring_enlargement
    (generic_model_evaluation_extension volume_mv_polynomial_zeros_eq_zero) hc m m' hSameForm

end ImportedTopFormModel

theorem exists_regular_model (hR : existsRegularModel) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
        isScaledEmbedding i (thetaConstant M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
          isThetaRealization L i τ M F ρ ∧ ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 :=
  exists_regular_model_specialization thetaIdeal_isPrime hR g

end ArithmeticCore.AbelianHeights2
