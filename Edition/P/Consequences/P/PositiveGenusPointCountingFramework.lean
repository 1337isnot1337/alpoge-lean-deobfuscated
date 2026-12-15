/- Reading edition
Defines rational point counting and cubic presentation hypotheses and combines the
auxiliary estimates to obtain a positive genus bound after three growth jumps.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open NumberField Height Real Module Polynomial IntermediateField ArithmeticCore.V.Vojta ArithmeticCore.ReciprocalDifferenceHeights ArithmeticResults.Curves2

def PlanePointsInBox (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def PointBoundWithCondition (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → IsCurveFunctionField ℚ K → 1 ≤ genus2 ℚ K → importedIsModel P x y → DegreeLe2 P n →
    P.IsPrimitive → Q P → PlanePointsInBox P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def PositiveGenusPointBound (G : ℕ → ℕ) : Prop := PointBoundWithCondition (fun _ => True) G

def SplitCubicData {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), FractionBounds S d n A B ∧ FractionBounds S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def SimpleGeneratorImpliesGenusZero : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), IsCurveFunctionField ℚ K → ℚ⟮s⟯ = ⊤ → genus2 ℚ K = 0

def GenusOneCubicPresentation : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → importedIsModel P x y → genus2 ℚ K = 1 → DegreeLe2 P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → PlanePointsInBox P J T →
      SplitCubicData (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def NumberFieldDescendable (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → SplitCubicData (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), NumberFieldBounds2 (G n) (G n * J) F ∧
      SplitCubicData (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def CommonZeroBound : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe2 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def PlaneDataCountingBound (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → DegreeLe2 P n → PlanePointsInBox P J T → NumberFieldBounds2 n J F →
    SplitCubicData (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure AuxiliaryParameterEstimates : Prop where
  line : PoleSpaceDimensionFormula → SimpleGeneratorImpliesGenusZero
  model : LaurentBranchExistence → SinglePoleDimensionBound → RationalOrCubicModel → BoundedFractionRepresentation → SimpleGeneratorImpliesGenusZero → GenusOneCubicPresentation
  scaled : ∀ G G', Lift G G' → BoundedNumberFieldZero G → NumberFieldDescendable G'
  common : CommonZeroBound
  cubic_point_bound_of_line : CommonZeroBound → NewPrimeLogBound → ∀ G G', Lift G G' → PrimeSupportCountingBound G → PlaneDataCountingBound G'
  monic : GenusOneCubicPresentation → CommonZeroBound → ∀ G G', Lift G G' → UniformAffineZeroCountBound G → NumberFieldDescendable G → PlaneDataCountingBound G →
    PointBoundWithCondition Monic G'
  shearMatrix : ∀ G G', Lift G G' → PointBoundWithCondition Monic G → PositiveGenusPointBound G'

theorem AuxiliaryParameterEstimates.positive_genus_bound_after_three_jumps (s : AuxiliaryParameterEstimates) (pairing_curve_input : PoleSpaceDimensionFormula) (branch : LaurentBranchExistence) (poleSubmodule : SinglePoleDimensionBound)
    (hHeight12 : RationalOrCubicModel) (fraction : BoundedFractionRepresentation) (meet : NewPrimeLogBound) {G : ℕ → ℕ} (h : Good G) (zero : BoundedNumberFieldZero G)
    (count : PrimeSupportCountingBound G) (high : HoldsAbove G UniformAffineZeroCountBound) : HoldsAbove (jump2^[3] G) PositiveGenusPointBound := by
  have up : ∀ i {G'}, (∀ b, jump2^[i + 1] G b ≤ G' b) → Lift (jump2^[i] G) G' := fun i _ hG => IteratedLift.lift (i := 0)
    ⟨h.jump_iterate_step_bounded i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump2]; exact hG b⟩
  have u₁ := up 0 (h.jump_iterate_mono 1 0)
  exact fun _ hG => s.shearMatrix _ _ (up 2 hG) (s.monic (s.model branch poleSubmodule hHeight12 fraction (s.line pairing_curve_input))
    s.common _ _ (up 1 (h.jump_iterate_mono 2 0)) (high _ (h.jump_iterate_mono 0 1)) (s.scaled _ _ u₁ zero)
      (s.cubic_point_bound_of_line s.common meet _ _ u₁ count))

end ArithmeticResults.IntegralPointCounting.QuotientClosure
