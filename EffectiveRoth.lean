import EffectiveRoth.Basic
import EffectiveRoth.Homogenize
import EffectiveRoth.Approximation
import EffectiveRoth.Exponents
import EffectiveRoth.CoordChange
import EffectiveRoth.ShearChoice
import EffectiveRoth.PositiveReduction
import EffectiveRoth.ValueBounds
import EffectiveRoth.PointWeights
import EffectiveRoth.PrimeContradiction
import EffectiveRoth.Resultant
import EffectiveRoth.GoodReduction
import EffectiveRoth.WittHensel
import EffectiveRoth.Dehomogenize
import EffectiveRoth.WittFactorization
import EffectiveRoth.BinaryForms
import EffectiveRoth.WitnessParameters
import EffectiveRoth.Computability
import EffectiveRoth.WittSetup
import EffectiveRoth.WittMultiplication
import EffectiveRoth.WittIdealWeights
import EffectiveRoth.SeparatedFactors
import EffectiveRoth.WittLinearEmbedding
import EffectiveRoth.AuxiliaryCounting
import EffectiveRoth.AuxiliaryWitness
import EffectiveRoth.WeightedWittEval
import EffectiveRoth.CoordinateTransferSetup
import EffectiveRoth.CoordinateTransfer
import EffectiveRoth.DerivativeShift
import EffectiveRoth.ProductNonvanishing
import EffectiveRoth.WittFactorBridge
import EffectiveRoth.WitnessSpecs
import EffectiveRoth.WitnessStageOne
import EffectiveRoth.WitnessStageTwo
import EffectiveRoth.WitnessAssembly
import EffectiveRoth.EliminationBridge
import EffectiveRoth.ExplicitCutoff
import EffectiveRoth.AlternativeBounds
import RationalAbc.Elimination.Assembly
/-!
# Effective Roth's theorem from uniform prime selection
The proofs below follow the argument in project 11 for the published bound.
They use the witness assembly in P.M57823 and the cutoff estimate in
P.M00090. The last step follows P.M45653. The original mathematics is
due to Alpöge, Anonymous and Claude.

The binary-form argument needs prime selection only at the levels
`witnessLevel n d t` and with three point coordinates, one relation
and two factors. `effective_roth_of_elimination_and_selection` uses this
special case. The final corollary supplies it from the same uniform
bound used for rational abc and applies the proved elimination theorem.
Uniform prime selection remains a hypothesis.
-/

namespace EffectiveRothReading

open RationalAbcReading
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedPoint
open EffectiveRothReading.PointWeights
open EffectiveRothReading.PrimeContradiction

-- Project 11 · P.M45653 · lines 9–15 · adapted
/-- Top-level reduction from any binary-form family bound `BinaryFormFamilyBound C`
satisfying `rothCutoff C d n ≤ publicRothCutoff d n` for `2 ≤ d` to the public
Effective Roth statement `EffectiveRothStatement`. -/
theorem effective_roth_of_binary_form_family (C : ℕ → ℕ → ℕ → ℕ)
    (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  intro n f hf hirr α hα x y hy hLog
  have hRoth := roth_family_of_binary_form_family C hC f.natDegree n hf f rfl hirr α hα x y hy
  apply hRoth
  have hCut : (rothCutoff C f.natDegree n : ℝ) ≤ publicRothCutoff f.natDegree n := by
    exact_mod_cast hBound f.natDegree n hf
  have hNorm : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible rfl hf hirr
  have hFactor : 0 ≤ 1 + Real.log (polyNorm f) :=
    add_nonneg zero_le_one (Real.log_nonneg hNorm)
  exact le_trans (mul_le_mul_of_nonneg_right hCut hFactor) hLog

/-- A positive-input bound for squarefree forms with `F(1, 0) ≠ 0` and a comparison of the
cutoff after the shear with the public cutoff imply `EffectiveRothStatement`. -/
theorem effective_roth_of_positive_input_family (C : ℕ → ℕ → ℕ → ℕ)
    (hPos : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
      1 / ((t : ℝ) + 1) ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ,
      IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d (κ + 1 / ((t : ℝ) + 1)) (C n d t) F)
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      rothCutoff (fun m e t => shearCutoff (C m e t) e) d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  refine effective_roth_of_binary_form_family (fun m e t => shearCutoff (C m e t) e) ?_ hBound
  intro n d t hn hd κ hκ hβ F hF
  have hShear :=
    binary_form_of_positive_inputs d (C n d t) (κ + 1 / ((t : ℝ) + 1)) hd
      (hPos n d t hn hd κ hκ hβ) F hF
  intro x y hxy hne hlog
  have h := hShear x y hxy hne hlog
  have heq : (d : ℝ) - κ - 1 / ((t : ℝ) + 1) = (d : ℝ) - (κ + 1 / ((t : ℝ) + 1)) - 0 := by ring
  rw [heq]
  exact h

/-- End-to-end reduction from two-stage `PrimeSelection terminalVanishing`, a nonvanishing
witness family (`NonvanishingWitness`), and the cutoff inequality to the verbatim public
`EffectiveRothStatement`. -/
theorem effective_roth_of_selection_and_witness (k : ℕ → ℕ → ℕ → ℕ) (J₀ Q : ℕ → ℕ → ℕ)
    (hSel : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 (k n d t)
        (J₀ n (k n d t)) (Q n (k n d t)))
    (hWit : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
      1 / ((t : ℝ) + 1) ≤ d - κ →
      ∃ K h e t₀ : ℕ,
        GoodParams n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        PrimeContradiction.NonvanishingWitness n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)))
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      rothCutoff
        (fun m e t => shearCutoff (scaledCutoff (J₀ m (k m e t)) (Q m (k m e t)) (k m e t)) e)
        d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  refine effective_roth_of_positive_input_family
    (fun m e t => scaledCutoff (J₀ m (k m e t)) (Q m (k m e t)) (k m e t)) ?_ hBound
  intro n d t hn hd κ hκ hβ F hF hF10
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hWit n d t hn hd κ hκ hβ
  exact positive_input_bound n d (k n d t) K h e t₀ (J₀ n (k n d t)) (Q n (k n d t))
    (κ + 1 / ((t : ℝ) + 1)) hd hG hN (hSel n d t hn hd) F hF hF10

-- Project 11 · P.M57823 · lines 22–26 and P.M75506 · lines 158–167
/-- Full nonvanishing witness family at `witnessLevel` from `Elimination` alone
(combining all 11 Roth witness branches from `P.M57823`). -/
theorem witness_family_of_elimination (hElim : Elimination) :
    WitnessParamsExist witnessLevel SimpleAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hC, he, hlam, hbal⟩ :=
    admissible_binary_parameters n d t hn hd κ hκ hβ
  have hAux : AuxiliaryWittPolynomialAt n d e ν :=
    auxiliary_witt_polynomial_exists n d e ν lam hC.1 he hlam hbal
  have hWit := nonvanishing_witness_of_inputs
    good_reduction_via_resultants
    witt_form_linear_factorization
    separated_witt_factor_ideal
    derivative_shift_approximationIdeal
    (eliminationBound hElim)
    binary_form_decompositions
    coordinate_transfer
    product_lift_nonvanishing
    n d (witnessLevel n d t) K h e t₀ ν (κ + 1 / ((t : ℝ) + 1))
    hd hG.2.2.2.2.2.2.2.2.1 hC hAux
  exact ⟨K, h, e, t₀, hG, hWit⟩

-- Project 11 · P.M00090 · lines 98–142 and P.M45653 · lines 9–15
/-- Apply the explicit cutoff after constructing the witness family from elimination.
Only prime selection at the indicated witness levels is needed. -/
theorem effective_roth_of_elimination_and_selection
    (hElim : Elimination)
    (hSel : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 (witnessLevel n d t)
        (heightEnvelope explicitGrowth 3 2 n (witnessLevel n d t))
        (heightEnvelope explicitGrowth 3 2 n (witnessLevel n d t))) :
    EffectiveRothStatement := by
  refine effective_roth_of_selection_and_witness witnessLevel
    (heightEnvelope explicitGrowth 3 2) (heightEnvelope explicitGrowth 3 2)
    hSel (witness_family_of_elimination hElim) ?_
  intro d n hd
  exact rothCutoff_le_publicRothCutoff d n hd

-- P.M00090, lines 101–107. The two thresholds use the same height envelope.
/-- The two shared hypotheses of the rational abc reduction imply the
published Effective Roth statement with its explicit cutoff. -/
theorem effective_roth_of_elimination_and_uniform_selection
    (hElim : Elimination)
    (uniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    EffectiveRothStatement := by
  apply effective_roth_of_elimination_and_selection hElim
  intro n d t hn _
  obtain ⟨hnk, h3k, -⟩ := witnessLevel_bounds n d t
  exact uniform (Fin 3) Unit (Fin 2) n 2 3 (witnessLevel n d t)
    (by simp) (by simp) (by simp) (by norm_num) h3k (by omega) hnk (by omega)

/-- Use the same elimination proof and the same selector as in rational abc. -/
theorem effective_roth_of_uniform_selection
    (uniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    EffectiveRothStatement :=
  effective_roth_of_elimination_and_uniform_selection
    RationalAbcReading.Elimination.elimination uniform

end EffectiveRothReading
