import EffectiveRoth.ExplicitCutoff
import EffectiveRoth.Computability
import EffectiveRoth.AuxiliaryWitness

/-!
# Alternative bounds for binary forms

Project 11 includes two different elimination schedules and two different
tests of admissibility. Both tests can feed the same witness assembly.
Here we keep those implications separate from the explicit Roth bound.
The final section transfers a square-root exponent from binary forms
to rational approximation under its own hypothesis.
-/

namespace EffectiveRothReading

-- P.M10391 lines 10–22. Compare the elimination cost (N + 1)^(2^S)
-- with (N + S + 4)^(2S + 2) in P.M74725. The public bound uses the latter.
def iteratedElimBound (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def iteratedParamH (n d t : ℕ) : ℕ :=
  iteratedElimBound (2 * (n - 1)) (paramE n d t) + paramK n d t + 4 * n

def iteratedWitnessLevel (n d t : ℕ) : ℕ :=
  6 * iteratedParamH n d t + paramE n d t + 8 * (d + 2)

def iteratedWitnessCutoff (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  shearCutoff (scaledCutoff (B (iteratedWitnessLevel n d t)) (B (iteratedWitnessLevel n d t))
    (iteratedWitnessLevel n d t)) d

-- P.M10391 lines 68–73. These specify witness existence at the iterated schedule.
def IteratedWitnessParams (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  WitnessParamsExist iteratedWitnessLevel adm

def IteratedBinomialWitnessParams : Prop := IteratedWitnessParams BinomialAdmissible

-- P.M75506 line 11. Both coordinates have the same depth.
abbrev binaryWittDepth (n : ℕ) : Fin 2 → ℕ := fun _ => n

-- P.M75506 lines 58–61, 118–120 and 127–138.
-- The binomial route needs a scaling law on the lower half of the unit interval.
def BinomialAuxiliaryCriterion : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      binomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    AuxiliaryWittPolynomialAt n d e ν

def BinomialScaling : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
    binomialTail n (c * s) ≤ c * binomialTail n s

def BinomialParameterChoice : Prop :=
  BinomialScaling → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, BinomialAdmissible n d κ →
    1 / ((t : ℝ) + 1) ≤ d - κ →
      ∃ K h e t₀ ν : ℕ, GoodWitnessParams n d (witnessLevel n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        WitnessConstraints n d (witnessLevel n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
        (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
          binomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

-- The simple criterion uses the real parameter lam in place of the binomial tail.
def SimpleParameterChoice : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      GoodWitnessParams n d (witnessLevel n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      WitnessConstraints n d (witnessLevel n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

-- P.M75506 lines 147–156. Supply all eight arithmetic inputs to assemble.
theorem witnesses_of_binomial_parameters (scaling : BinomialScaling)
    (params : BinomialParameterChoice) (aux : BinomialAuxiliaryCriterion)
    (assemble : NonvanishingWitnessOfInputs) (good : GoodReductionProp)
    (factor : WittFactorizationProp) (separate : SeparatedFactorsProp)
    (shift : DerivativeShiftProp) (elim : EliminationBoundProp)
    (decompose : BinaryFormDecompProp) (transfer : CoordinateTransferProp)
    (product : ProductNonvanishingProp) : WitnessParamsExist witnessLevel BinomialAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hC, he, hν, htail⟩ := params scaling n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, assemble good factor separate shift elim decompose transfer product
    n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hC (aux n d e ν hC.1 he hν htail)⟩

-- P.M75506 lines 158–167. Only the parameter choice and auxiliary criterion change.
theorem witnesses_of_simple_parameters (params : SimpleParameterChoice)
    (aux : AuxiliaryWittPolynomialExists) (assemble : NonvanishingWitnessOfInputs)
    (good : GoodReductionProp) (factor : WittFactorizationProp) (separate : SeparatedFactorsProp)
    (shift : DerivativeShiftProp) (elim : EliminationBoundProp)
    (decompose : BinaryFormDecompProp) (transfer : CoordinateTransferProp)
    (product : ProductNonvanishingProp) : WitnessParamsExist witnessLevel SimpleAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hC, he, hl, hbal⟩ := params n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, assemble good factor separate shift elim decompose transfer product
    n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hC (aux n d e ν lam hC.1 he hl hbal)⟩

-- P.M97282 lines 50–56 and 60–66. These separate thresholds for the
-- constant term and the coefficient of the logarithmic norm.
def SqrtFormBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, evalForm F x y ≠ 0 → C0 + C1 * Real.log (formNorm F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(evalForm F x y : ℝ)|

def SqrtFormFamily : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, SqrtFormBound d β C0 C1

def SqrtApproximationBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (polyNorm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def SqrtApproximationFamily : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, SqrtApproximationBound d β C0 C1

-- P.M05058 line 57.
def SqrtBoundTransfer : Prop := SqrtFormFamily → SqrtApproximationFamily

-- P.M40701 lines 16–24. A nonzero evaluation forces the norm to be at least one.
theorem sqrtFormBound_mono {d : ℕ} {β C0 C1 C0' C1' : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ C1')
    (hF : SqrtFormBound d β C0 C1) : SqrtFormBound d β C0' C1' := by
  intro F hom hsq x y hxy hcut
  apply hF F hom hsq x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [evalForm])
  have hL := Real.log_nonneg (one_le_formNorm hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

-- P.M40701 lines 327–432. Near the root, use P.M13979 to upper-bound
-- the homogenized value. The extra terms A and B in the cutoff absorb
-- the factor d L (L + 1)^d at the cost of one additional power β.
theorem sqrt_approximation_of_form_bound {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (hslack : β ≤ d - Real.sqrt (2 * d)) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : SqrtFormBound d β C0 C1) :
    SqrtApproximationBound d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy hcut
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : evalForm (homogenize d f) x y ≠ 0 := eval_homogenize_ne_zero hfd
      (by omega) hirr x y hy.ne'
  have hLc : formNorm (homogenize d f) = polyNorm f := formNorm_homogenize d f
  have hL : 1 ≤ polyNorm f := by
    rw [← hLc]
    apply one_le_formNorm
    intro h
    apply hF0
    rw [h]
    simp [evalForm]
  have hlog : 0 ≤ Real.log (polyNorm f) := Real.log_nonneg hL
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have hbudget : 4 + A + B * Real.log (polyNorm f) ≤ Real.log y := by
    nlinarith [mul_nonneg hC1 hlog]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push Not at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 hlog]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  have hUpper := abs_eval_homogenize_le hfd (by omega) hirr hα hy (lt_of_not_ge h1).le
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have hFormCutoff : C0 + C1 * Real.log (formNorm (homogenize d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 hlog]
  have hForm := hF (homogenize d f) (isHomogeneous_homogenize hfd.le)
    (squarefree_homogenize hfd hirr) x y hF0 hFormCutoff
  have hpow : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have hLpos : 0 < polyNorm f := by linarith
  have hLsucc : 0 < polyNorm f + 1 := by linarith
  have hfactorPos : 0 < (d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d := mul_pos (mul_pos hdpos hLpos)
      (pow_pos hLsucc d)
  have hlogD : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdpos
  have hlogTwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hlogSucc : Real.log (polyNorm f + 1) ≤ 1 + Real.log (polyNorm f) := by
    have h2 : polyNorm f + 1 ≤ 2 * polyNorm f := by linarith
    have := Real.log_le_log hLsucc h2
    rw [Real.log_mul two_ne_zero hLpos.ne'] at this
    linarith
  have hlogFactor : Real.log ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (polyNorm f) := by
    rw [Real.log_mul (mul_pos hdpos hLpos).ne' (pow_ne_zero _ hLsucc.ne'),
      Real.log_mul hdpos.ne' hLpos.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hlogSucc hdpos.le]
  have hpay : 2 * d - 1 + (d + 1) * Real.log (polyNorm f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left hbudget hβ.le, mul_nonneg (sub_nonneg.mpr hB) hlog,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) hlog]
  have key : (d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff hfactorPos (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have hsplit : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [hsplit]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := hpow
      _ < |((evalForm (homogenize d f) x y : ℤ) : ℝ)| := hForm
      _ ≤ (y : ℝ) ^ d * (d * polyNorm f * (polyNorm f + 1) ^ d * |α - x / y|) := hUpper
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

-- P.M40701 lines 434–441. Increasing both cutoffs lets us assume nonnegativity.
theorem sqrt_approximation_family_of_forms : SqrtBoundTransfer := by
  intro hR d hd β hβ hslack
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ hslack
  have hβne : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact sqrt_approximation_of_form_bound hd hβ hslack (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (sqrtFormBound_mono (le_max_left _ _) (le_max_left _ _) hF)

end EffectiveRothReading
