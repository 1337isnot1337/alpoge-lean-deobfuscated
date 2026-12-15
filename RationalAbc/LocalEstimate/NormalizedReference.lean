import RationalAbc.LocalEstimate.CongruenceErrors
import RationalAbc.LocalEstimate.ReferencePullback
import RationalAbc.LocalEstimate.PathReference

/-!
# The lower reference bound from a single normalized estimate

Project 11, P.M04019:148–175, P.M40186:174–183 and P.M70656:15–63.
Start with the point estimate at zero, before constructing a Path.
Scaling the moved object y by 1/k uses weights a. Cancelling that
factor changes the weights to k • a. The inverse motion must respect
distances with these scaled weights and preserve the degree of y.

The point estimate can come from SectionCosts.at_query. The exact
reindexing, the pulled-back object y' with the stated bounds, and the
height and symmetry hypotheses of reference_lower remain inputs.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.Preliminary.Selection.IntegerFrame
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support
open ResidueSampling LocalGeometry.PrimeCosts.Congruence

variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C k : ℕ}
  {B : IntegerFrame (T := T) S J} {H : CutGeometry D}
  {f : IntegerAtom T → D.carrier} {L : Levels.Geometry A}

theorem TopControl.reference_of_normalized {M : MovingCuts B H Q f} (R : TopControl M)
    (pre : Preconditions S b C J t Q) (model : Levels.LocalModel L)
    (hk : k = Q ^ 122) {x : ℝ} (gap : x ≤ -t ^ 2)
    {α γ : Label T.dep} {a : Label T.dep × Fin T.n → ℝ≥0}
    {y y' : A.Global} {tuple : Label T.dep → A.Ω → ℤ}
    (normalized : CloseOn S (undo tuple α γ 0) a (L.scale (k : ℝ≥0)⁻¹ y)
      ((S.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + S.lam * √((T.n : ℝ) / k))
      (100 * tolerance J - 2 * k * Real.exp x) (J ^ 6 + J ^ 5))
    (h : fromArithmetic A = Coordinates.experiment) (loc : ∀ i, A.localMap (B.Z i))
    (r : Equiv.Perm A.Ω) (hr : Reindexes h r)
    (frame : tuple = fun i => B.Z i ∘ r)
    (move : ∀ P ∈ S.primes, ∀ E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n),
      A.uniform (fun ω i => E i ω) →
      A.distance P (A.reduce P y') (S.ζ P E ((k : ℝ≥0) • a)) =
        A.distance P (A.reduce P y) (S.ζ P (fun i => E i ∘ r) ((k : ℝ≥0) • a)))
    (invariant : A.degree y' = A.degree y)
    (agree : ∀ P ∈ S.primes, ∀ g : R.units.Symmetry, ∃ g' : (model.fibre P).Symmetry,
      (model.fibre P).reindex g' = R.units.reindex g ∧
      (model.fibre P).act g' = R.units.act P g)
    (reg : A.regular y')
    (steps : A.stepBound y' (Q ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊))
    (degree : A.degree y' ≤ (Q : ℝ) ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊ * J ^ 2)
    (norm : R.norm y' ≤ k * (Q : ℝ) * S.lam)
    {reference height : ℝ} (dual : R.dual y' = A.degree y' - height)
    (local_bound : k * (reference - (S.lam : ℝ) / (Q : ℝ) ^ 9 * S.lam * J) ≤ height) :
    k * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤ A.degree y := by
  have pos : 0 < k := by rw [hk]; exact pow_pos (by have := pre.large; omega) _
  have scaled := close_of_normalized pre model hk gap normalized
  rw [frame] at scaled
  have pulled := CloseOn.at_original_frame (α := α) (γ := γ) (k := k)
    (a := (k : ℝ≥0) • a) (y := y) (y' := y') pre h r hr loc move scaled
  exact (R.reference_lower pre model agree pos reg steps degree norm dual local_bound pulled).trans_eq
    invariant

end RationalAbcReading.Preliminary.Selection.IntegerFrame
