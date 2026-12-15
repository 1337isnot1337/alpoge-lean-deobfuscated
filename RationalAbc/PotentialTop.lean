import RationalAbc.PotentialLower
import RationalAbc.FixedVectors

/-!
# The potential of an entire expression

The top estimate is applied to the unit filtration of the evaluated
expression, pulled back along the motion. The duality formula changes
the sign. Its norm is at most one, while the approximation term
Q¹¹ λ J · Q⁻¹⁵ contributes exactly λ J / Q⁴.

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
  {f : IntegerAtom T → D.carrier}

-- Project 11 · P.M97351 · lines 144–149
-- Project 11 · P.M14276 · lines 55–56, 151–156
-- The step bound uses Q^10 times the integer part of J^(1/10).
-- The power J^(1/4) in the size witness serves a different estimate.
structure TopControl (M : MovingCuts B H Q f) where
  units : UnitFiltrations D
  pull : M.Motion → A.Global → A.Global
  norm : A.Global → ℝ
  dual : A.Global → ℝ
  -- Project 11 · P.M96521 · lines 158–176
  -- Project 11 · P.M11911 · lines 12–16, 72–73, 85–87
  bounded : ∀ g X, D.regular X → -D.degree X ≤ (Q : ℝ) ^ 9 * J ^ 2 →
    A.regular (pull g (units.globalUnit X)) ∧
      A.stepBound (pull g (units.globalUnit X)) (Q ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊) ∧
      A.degree (pull g (units.globalUnit X)) ≤ (Q : ℝ) ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊ * J ^ 2
  norm_sq : ∀ g X, D.regular X → norm (pull g (units.globalUnit X)) ^ 2 ≤ 1
  -- Project 11 · P.M12104 · lines 43–48, 59–62
  dual_unit : ∀ g X, D.regular X → dual (pull g (units.globalUnit X)) = -M.Ψ g X
  -- Project 11 · P.M15248 · lines 55–88
  transport : ∀ z y e p m,
    Agrees A (M.tuple (M.move z)) (shearInteger z B.Z) (tolerance J) →
    units.NearFixed B y e (p + tolerance J) m →
    units.NearFixed B (pull (M.move z) y) e p m
  estimate : ∀ y e, A.regular y → A.stepBound y (Q ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊) →
    A.degree y ≤ (Q : ℝ) ^ 10 * ⌊J ^ (1 / 10 : ℝ)⌋₊ * J ^ 2 → 0 ≤ e →
    units.NearFixed B y e (10 * tolerance J) ((Q : ℝ) ^ 10 * J ^ 6) →
    -dual y ≤ (S.lam : ℝ) / (Q : ℝ) ^ 10 * J * norm y +
      (Q : ℝ) ^ 11 * S.lam * J * e + (S.lam : ℝ) / (Q : ℝ) ^ 40 * J

-- Project 11 · P.M11911 · lines 65–102
theorem TopControl.top {M : MovingCuts B H Q f} (R : TopControl M)
    (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (z : T.ι → ℤ) (x : LatticeExpression (IntegerAtom T))
    (hz : InBox B.q B.cap J Q z) (hx : x.All (B.admissible Q)) (hw : leafCount x ≤ Q) :
    M.Ψ (M.move z) (x.eval f) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 * J := by
  obtain ⟨reg, deg, fixed⟩ := R.units.fixed_unit M h pre bounds x hx hw
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  let Y := R.pull (M.move z) (R.units.globalUnit (x.eval f))
  have good : R.units.NearFixed B Y (1 / (Q : ℝ) ^ 15) (10 * tolerance J)
      ((Q : ℝ) ^ 10 * J ^ 6) := by
    refine R.transport z _ _ _ _ (M.agrees z hz) ?_
    obtain ⟨bad, count, local_bound⟩ := fixed
    refine ⟨bad, count.trans ?_, fun P hP outside E hE =>
      local_bound P hP outside E ⟨hE.1, hE.2.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num))
        (by positivity)
    · linarith [show 0 ≤ tolerance J by unfold tolerance; positivity]
  obtain ⟨r, s, d⟩ := R.bounded (M.move z) _ reg deg
  have upper := R.estimate Y _ r s d (by positivity) good
  have hn : R.norm Y ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact R.norm_sq _ _ reg) zero_le_one
  have e₁ := mul_le_of_le_one_right
    (show 0 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 10 * J by positivity) hn
  have e₂ : (Q : ℝ) ^ 11 * S.lam * J * (1 / (Q : ℝ) ^ 15) =
      (S.lam : ℝ) / (Q : ℝ) ^ 4 * J := by field_simp
  have e₃ := potential_allowance (i := 10) (j := 40) pre (by norm_num) (by norm_num)
  have hd : R.dual Y = -M.Ψ (M.move z) (x.eval f) := R.dual_unit _ _ reg
  linarith only [upper, e₁, e₂, e₃, hd]

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
