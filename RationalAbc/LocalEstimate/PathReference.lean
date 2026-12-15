import RationalAbc.PotentialTop
import RationalAbc.LevelSystems
import RationalAbc.RankBudgets

/-!
# Paying for the lower reference inequality

Project 11, P.M70656:15–63. Pull the object at index zero back to
the original frame before applying this argument. The local height
input and the estimate for near-fixed objects are P.M97351:144–155.
At a good prime use the witness family itself as the fixed vector.

We assume a regular pulled-back object with the stated approximation,
compatible symmetries, degree and step bounds, a dual identity and
a local height bound. For the required norm bound N Q λ, the archive
estimate N (0.9 Q λ + λ) suffices once Q ≥ 10.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.Preliminary.Selection.IntegerFrame
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {H : CutGeometry D}
  {f : IntegerAtom T → D.carrier} {L : Levels.Geometry A}

theorem UnitFiltrations.nearFixed_of_close (U : UnitFiltrations D)
    (model : Levels.LocalModel L)
    (agree : ∀ P ∈ S.primes, ∀ g : U.Symmetry, ∃ g' : (model.fibre P).Symmetry,
      (model.fibre P).reindex g' = U.reindex g ∧ (model.fibre P).act g' = U.act P g)
    {y : A.Global} {a : Label T.dep × Fin T.n → ℝ≥0} {e p m : ℝ}
    (close : CloseOn S B.Z a y e p m) : U.NearFixed B y e p m := by
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count, fun P hP outside E hE => ⟨S.ζ P E a, ?_, good P hP outside E hE⟩⟩
  intro g fixed
  obtain ⟨g', idx, act⟩ := agree P hP g
  have eq := (model.witness_rules S hP).equivariant E a g' hE.1
  rwa [idx, act, show (fun i => E i ∘ U.reindex g) = E from funext fixed] at eq

/-- For mass = N J λ, divide the error budget into multiples of mass
bounded by ε₉, ε₃₉ and ε₄₀. Here εᵢ = λ / q^i and ε₃₉ + ε₄₀ ≤ ε₉. -/
private theorem reference_error {q lam J N r : ℝ} (hq : 100 ≤ q) (hl : 1 ≤ lam)
    (hJ : 0 ≤ J) (hN : 1 ≤ N) (hr : r ≤ N * q * lam) :
    lam / q ^ 10 * J * r + q ^ 11 * lam * J * (N * (lam / q ^ 50)) + lam / q ^ 40 * J ≤
      2 * (lam / q ^ 9) * (N * J * lam) := by
  have qp : 0 < q := by linarith
  have lp : 0 < lam := by linarith
  have np : 0 < N := by linarith
  let mass := N * J * lam
  have big : J ≤ mass := by
    unfold mass
    exact (le_mul_of_one_le_left hJ hN).trans (le_mul_of_one_le_right (by positivity) hl)
  have first : lam / q ^ 10 * J * r ≤ lam / q ^ 9 * mass := by
    refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ lam / q ^ 10 * J by positivity)).trans_eq ?_
    unfold mass
    field_simp
  have next : q ^ 11 * lam * J * (N * (lam / q ^ 50)) = lam / q ^ 39 * mass := by
    unfold mass
    field_simp
  have small (i : ℕ) (hi : 10 ≤ i) : 2 * (lam / q ^ i) * mass ≤ lam / q ^ 9 * mass := by
    have ratio : q * (lam / q ^ 10) = lam / q ^ 9 := by field_simp
    have bound := div_le_div_of_nonneg_left lp.le (show 0 < q ^ 10 by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ q) hi)
    refine mul_le_mul_of_nonneg_right ?_ (hJ.trans big)
    rw [← ratio]
    exact mul_le_mul (by linarith) bound (by positivity) qp.le
  have last := mul_le_mul_of_nonneg_left big (show 0 ≤ lam / q ^ 40 by positivity)
  change _ ≤ 2 * (lam / q ^ 9) * mass
  linarith only [first, next, last, small 39 (by decide), small 40 (by decide)]

/-- We assume dual and local_bound for a real height. P.M12104:21–22
uses log(q) times a Busemann function at a prime q. To undo a change
of frame we also need degree invariance as in P.M40186:180–183. -/
theorem TopControl.reference_lower {M : MovingCuts B H Q f} (R : TopControl M)
    (pre : Preconditions S b C J t Q) (model : Levels.LocalModel L)
    (agree : ∀ P ∈ S.primes, ∀ g : R.units.Symmetry, ∃ g' : (model.fibre P).Symmetry,
      (model.fibre P).reindex g' = R.units.reindex g ∧
      (model.fibre P).act g' = R.units.act P g)
    {N : ℕ} (pos : 0 < N) {y : A.Global} {reference height : ℝ}
    (reg : A.regular y)
    (steps : A.stepBound y (Q ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊))
    (degree : A.degree y ≤ (Q : ℝ) ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊ * J ^ 2)
    (norm : R.norm y ≤ N * (Q : ℝ) * S.lam)
    (dual : R.dual y = A.degree y - height)
    (local_bound : N * (reference - (S.lam : ℝ) / (Q : ℝ) ^ 9 * S.lam * J) ≤ height)
    {a : Label T.dep × Fin T.n → ℝ≥0}
    (close : CloseOn S B.Z a y (N * ((S.lam : ℝ) / (Q : ℝ) ^ 50))
      (10 * tolerance J) ((Q : ℝ) ^ 10 * J ^ 6)) :
    N * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤ A.degree y := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hl : 1 ≤ (S.lam : ℝ) := by linarith [pre.ranges.2.1]
  have hJ : 0 ≤ J := by linarith [pre.ranges.1]
  have hn : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr pos
  have fixed := R.units.nearFixed_of_close (B := B) model agree close
  have upper := R.estimate y _ reg steps degree (by positivity) fixed
  have error := upper.trans (reference_error hQ hl hJ hn norm)
  linarith only [dual, local_bound, error]

end RationalAbcReading.Preliminary.Selection.IntegerFrame
