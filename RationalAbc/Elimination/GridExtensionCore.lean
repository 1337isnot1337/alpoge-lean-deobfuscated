import RationalAbc.Elimination.MultislotCriterion
import RationalAbc.Elimination.GridVanishingTransport
import RationalAbc.Elimination.TranslatedDerivative
import RationalAbc.PreliminaryRules

/-!
# From grid vanishing to vanishing at every integer point

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M78561.
Substitution preserves evaluation, controls the upper weight and transports
strict vanishing. The zero criterion in every dimension then extends vanishing
from the grid to all integer points. The last theorem needs level-zero reduction.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M04901 · lines 151–153
-- The source treats commutative rings. This application uses only fields.
def GridSubstitutionVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d n : ℕ) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin d) ℤ), (∀ l, dep l ≤ n) →
    ∀ (z : Fin d → ℤ) {θ : ℝ} {R : WittCoordinatePolynomial K dep},
      R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ →
      evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
        translatedWeightAbove _ K (integerWittPoint p K z) 1 θ

-- Project 11 · P.M00775 · line 92
def GridExtensionReduction : Prop :=
  (∀ d, GridZeroCriterion d) → RationalAbcReading.Preliminary.GridExtension gridBound

-- Project 11 · P.M78561 · lines 9–23 · adapted
-- Apply the zero criterion to each substituted derivative, then evaluate
-- the resulting identity at the required integer point.
theorem grid_extension_of_vanishing_transport (vanish : GridSubstitutionVanishing) :
    GridExtensionReduction := by
  intro grid d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  refine mem_translatedWeightAbove_iff_vanish.2 fun I hI => ?_
  have hUpper : wittDerivative p K I Q ∈ weightAtMost p dep K 1 N :=
    mem_weightAtMost_iff.2 fun a ha =>
      (mem_weightAtMost_iff.1 (derivative_weightAtMost I hQ) a ha).trans
        (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hInd : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) →
      wittDerivative p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := by
    intro ω h
    change translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l))
      (wittDerivative p K I Q) ∈ weightAbove p dep K 1 θ
    refine mem_weightAbove_iff.2 fun a ha => ?_
    have h1 := mem_weightAbove_iff.1
      (show translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l))
        (wittDerivative p K I Q) ∈ weightAbove p dep K (indicatorWeight T)
          (θ' + θ - indexWeight p (indicatorWeight T) I) from
        derivative_vanishingAt I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight T) a ≤ indexWeight p 1 a :=
      RationalAbcReading.Membership.indexWeight_mono (fun l => by unfold indicatorWeight; split_ifs <;> simp) a
    linarith
  have hSub : evalWitt K dep (gridSubstitution p n K dep Ξ) (wittDerivative p K I Q) ∈
      weightAtMost p (constantDepth d n) K 1 (M * θ) :=
    mem_weightAtMost_iff.2 fun a ha =>
      (mem_weightAtMost_iff.1 (grid_substitution_weight (Ξ := Ξ) hn hΞ hUpper) a ha).trans hN
  have h0 := grid d n M p hp K θ _ hθ hSub fun ω h => vanish p d n K ι dep Ξ hn ω (hInd ω h)
  rw [← grid_substitution_eval (Ξ := Ξ) hn z, h0, map_zero]

-- The original commutative-ring transport has now been proved.
-- Project 11 · P.M78561 · lines 9–23
theorem grid_extension : GridExtensionReduction :=
  grid_extension_of_vanishing_transport (by
    intro p _ d n K _ _ ι _ _ dep Ξ
    exact grid_substitution_vanishing (Ξ := Ξ))

-- Supply the original dimension induction; the earlier reduction is explicit.
theorem grid_extension_from_level_zero (reduce : LevelZeroReduction) :
    RationalAbcReading.Preliminary.GridExtension gridBound :=
  grid_extension (multislot_zero_criterion reduce)

end RationalAbcReading.Elimination
