import RationalAbc.RankCuts

/-!
# Following a lift under a small change of sample

A motion sends the original integer frame to a new tuple. If this
tuple differs from the requested shear with probability at most π,
we may use a sample coupled to the shear at 90π in any estimate
valid for samples coupled to the moved frame at 100π.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

open ResidueSampling
variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {H : CutGeometry D}

-- Project 11 · P.M63113 · lines 23–24
def Agrees (A : ArithmeticData) {σ : Type} (Z Z' : σ → A.Ω → ℤ) (δ : ℝ) : Prop :=
  A.probability (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ δ

-- Project 11 · P.M18426 · lines 22–28
def CloseOn {n : ℕ} (S : SizeWitness A n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → A.Ω → ℤ) (a : σ × Fin n → ℝ≥0) (y : A.Global) (e p m : ℝ) : Prop :=
  S.exceptAtMost m fun P => ∀ E, A.coupled ((P : ℕ) ^ n) Z E p →
    A.distance P (A.reduce P y) (S.ζ P E a) ≤ e

-- Project 11 · P.M40161 · lines 96–101, 108–113
-- The changed tuple and the original coupling contribute two failure
-- events. Their union bounds the failure of the new coupling.
theorem CloseOn.change_frame (h : fromArithmetic A = Coordinates.experiment)
    {n : ℕ} {W : SizeWitness A n} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z Z' : σ → A.Ω → ℤ} {a : σ × Fin n → ℝ≥0} {y : A.Global} {e e' p p' δ m : ℝ}
    (close : CloseOn W Z a y e p m) (agree : Agrees A Z Z' δ) (he : e ≤ e')
    (hp : p' + δ ≤ p) : CloseOn W Z' a y e' p' m := by
  have union : ∀ U V R : A.Ω → Prop, (∀ ω, U ω → V ω ∨ R ω) →
      A.probability U ≤ A.probability V + A.probability R := by
    change ∀ U V R : (fromArithmetic A).Ω → Prop, (∀ ω, U ω → V ω ∨ R ω) →
      (fromArithmetic A).probability U ≤ (fromArithmetic A).probability V + (fromArithmetic A).probability R
    rw [h]
    intro U V R sub
    exact (Coordinates.probability_mono sub).trans
      (MeasureTheory.measureReal_union_le {ω | V ω} {ω | R ω})
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count, fun P hP outside E hE =>
    (good P hP outside E ⟨hE.1, ?_⟩).trans he⟩
  refine le_trans ?_ ((add_le_add hE.2 agree).trans hp)
  apply union
  rintro ω ⟨α, hbad⟩
  by_cases hα : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rwa [← hα]⟩
  · exact Or.inr ⟨α, hα⟩

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
