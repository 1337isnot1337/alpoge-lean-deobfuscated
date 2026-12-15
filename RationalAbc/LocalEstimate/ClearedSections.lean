import RationalAbc.LocalEstimate.ValueCancellation

/-!
# Clearing a denominator at the evaluation point s

Assume a family of coefficient spaces admits polynomial multiples
and cancellation of a linear factor. Define the cleared space by
requiring some nonzero polynomial multiplier to give a represented
vector. Write this multiplier as (X − s)^k times q with q(s) nonzero.
Cancel all k copies of X − s. The value of the remaining polynomial
is q(s) times the original value.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M77634.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {a : ∀ e : ℕ, M.Sub (Fin e)}

-- Project 11 · P.M77634 · lines 72–81, using P.M56262
/-- The multiplicative closure needed for clearing denominators. -/
def AdmitsMultiples (a : ∀ e : ℕ, M.Sub (Fin e)) : Prop :=
  ∀ {q : K[X]} {e e' : ℕ}, e + q.natDegree ≤ e' →
    (a e).map (multiply q e e') ≤ a e'

def Represented (a : ∀ e : ℕ, M.Sub (Fin e)) (w : RatFunc K ⊗[K] M.W) : Prop :=
  ∃ e, ∃ y ∈ (a e).1, w = vectorPolynomial K e y

theorem Represented.combine (closed : AdmitsMultiples a)
    {w w' : RatFunc K ⊗[K] M.W} (hw : Represented a w) (hw' : Represented a w') (q q' : K[X]) :
    Represented a (embedPolynomial q • w + embedPolynomial q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have first : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have second : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (closed first ⟨y, hy, rfl⟩) (closed second ⟨y', hy', rfl⟩),
    by rw [map_add, vectorPolynomial_multiply first, vectorPolynomial_multiply second]⟩

-- Project 11 · P.M77634 · lines 83–97
def CancelsParameter (a : ∀ e : ℕ, M.Sub (Fin e)) : Prop :=
  ∀ (s : K) (e : ℕ), (a (e + 1)).comap2 (multiply (X - C s) e (e + 1)) ≤ a e

theorem Represented.cancel [IsAlgClosed K] (cancel : CancelsParameter a) {s : K}
    {w : RatFunc K ⊗[K] M.W} (hw : w ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K M.W))
    (h : Represented a (parameter s • w)) : Represented a w := by
  obtain ⟨e, y, hy, eq⟩ := h
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (parameter_ne_zero s) ?_⟩
    simp [eq, vectorPolynomial_sum]
  | succ e =>
    obtain ⟨x, hx, mul⟩ := cancel_parameter hw y eq
    exact ⟨e, x, cancel s e (Sub.mem_comap2.2 (mul.symm ▸ hy)), hx⟩

-- Project 11 · P.M77634 · lines 117–130
def clearedSpace (closed : AdmitsMultiples a) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ Represented a (embedPolynomial q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.combine closed hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.combine closed hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← clear_reduced r]
    congr 1
    ring

-- Project 11 · P.M77634 · lines 99–115, 151–166
/-- The cancellation proof uses algebraic closure in reconstruction.
After removing powers of X − s the cofactor is nonzero at s. -/
theorem value_in_image [IsAlgClosed K] (closed : AdmitsMultiples a)
    (cancel : CancelsParameter a) (s : K) (T : M.Sub Unit)
    (read : ∀ e, (a e).map (evaluation (s, 1) e) ≤ T)
    {w : RatFunc K ⊗[K] M.W} (hw : w ∈ clearedSpace closed)
    {x : M.W} (value : HasValue s w x) : x ∈ slotSubspace T := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', eq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [eq, map_mul, map_pow, embed_parameter, mul_smul] at h
  have val := value_polynomial_smul q' value
  have strip (n : ℕ) :
      Represented a (parameter s ^ n • (embedPolynomial q' • w)) →
      Represented a (embedPolynomial q' • w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [pow_succ', mul_smul] at hn
      have reg := regular_smul (s := (s : OnePoint K)) (regular_parameter_pow s (a := (n : ℤ)) (by positivity))
        (value_regular val)
      rw [zpow_natCast] at reg
      exact ih (hn.cancel cancel reg)
  obtain ⟨e, y, hy, exact_y⟩ := strip _ h
  have image : matrixAction M.W (evaluation (s, 1) e) y () ∈ slotSubspace T :=
    read e ⟨y, hy, rfl⟩
  rw [exact_y] at val
  rw [← val.unique (vectorPolynomial_value s e y)] at image
  exact (Submodule.smul_mem_iff _ fun hz => hq' (dvd_iff_isRoot.2 hz)).1 image

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
