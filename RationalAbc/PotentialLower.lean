import RationalAbc.MovingCuts

/-!
# The three lower bounds for an atom

Move the base cut and the reference point together. The potential
is unchanged. Moving only the cut costs the square root of rank
distance times a radius. For small integer points, MovingCuts.small
supplies a second motion with controlled displacement. Both costs enter.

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
  {L : Levels.Geometry A}

-- Project 11 · P.M11911 · lines 126–133
-- This also covers the exponents 4, 10 and 40 used for the upper bound.
theorem potential_allowance {i j : ℕ} (pre : Preconditions S b C J t Q)
    (hi : 4 ≤ i) (hj : 4 ≤ j) :
    (S.lam : ℝ) / (Q : ℝ) ^ 4 * J + (S.lam : ℝ) / (Q : ℝ) ^ i * J +
      (S.lam : ℝ) / (Q : ℝ) ^ j * J ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 * J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have h4 : ∀ k : ℕ, 4 ≤ k → (S.lam : ℝ) / (Q : ℝ) ^ k * J ≤ (S.lam : ℝ) / (Q : ℝ) ^ 4 * J :=
    fun k hk => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left S.lam.coe_nonneg
      (by positivity) (pow_le_pow_right₀ (by linarith) hk)) hJ.le
  have bound : 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (Q : ℝ) ^ 2 by nlinarith)
      (show 0 ≤ (S.lam : ℝ) * (Q : ℝ) ^ 2 by positivity)
    linarith only [h]
  linarith only [h4 i hi, h4 j hj, mul_le_mul_of_nonneg_right bound hJ.le]

namespace MovingCuts

variable (M : MovingCuts B H Q f)

-- Project 11 · P.M97351 · lines 215–216
def Ψ (g : M.Motion) (X : D.carrier) : ℝ :=
  D.degree X + Real.log (B.q : ℕ) * M.height g X

-- Project 11 · P.M11911 · lines 18–43
theorem lower_of_close (pre : Preconditions S b C J t Q) (g : M.Motion)
    {X Y : D.carrier} (degree : D.degree Y = D.degree X)
    (gap : rankGap D.rank X Y ≤ 1 / (Q : ℝ) ^ 30) :
    M.Ψ g X - (S.lam : ℝ) / (Q : ℝ) ^ 7 * J ≤ M.Ψ g Y := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have estimate := potential_shift_bound hQ gap M.radius_nonneg M.radius_bound
  have cost := mul_le_mul_of_nonneg_left (abs_le.1 (M.lipschitz g X Y)).2
    (Real.log_nonneg (Nat.one_le_cast.mpr B.q.2.one_lt.le))
  unfold Ψ
  linarith only [estimate, cost, degree]

-- Project 11 · P.M11911 · lines 104–162
theorem atom (h : fromArithmetic A = Coordinates.experiment) (model : Levels.LocalModel L)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q) (samples : B.HasSamples)
    (z : T.ι → ℤ) (a : IntegerAtom T) (hz : InBox B.q B.cap J Q z) (ha : B.admissible Q a)
    (allowed : a.y = z ∨ (a.y = 0 ∧ a.s ≤ a.t) ∨ (z = 0 ∧ SmallPoint B.q B.cap J Q a.y)) :
    -((S.lam : ℝ) / (Q : ℝ) ^ 2 * J) ≤ M.Ψ (M.move z) (f a) := by
  have zero : InBox B.q B.cap J Q 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have base : -((S.lam : ℝ) / (Q : ℝ) ^ 4 * J) ≤ M.Ψ (M.move 0) (M.cut (M.move 0) a) :=
    M.base a ha
  have same : ∀ g, M.Ψ g (M.cut g a) = M.Ψ (M.move 0) (M.cut (M.move 0) a) := fun g => by
    unfold Ψ
    rw [M.invariant g, M.degree g]
  have room := potential_allowance (i := 7) (j := 10) pre (by norm_num) (by norm_num)
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have h7 : 0 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 7 * J := by positivity
  have h10 : 0 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 10 * J := by positivity
  rw [M.value]
  rcases allowed with hy | ⟨hy, hst⟩ | ⟨hz0, small⟩
  · rw [hy, same]
    linarith only [base, room, h7, h10]
  · have neutral : ∀ w, InBox B.q B.cap J Q w →
        B.Approximates D (M.cut (M.move w) a) (B.atLevel (G := G) {a with y := 0} (M.level a))
          (1 / (Q : ℝ) ^ 32) 3 := by
      intro w hw
      exact M.compares h pre bounds ha zero
        (CloseOn.neutral (x := {a with y := w}) h model hst (M.close h pre ha (M.agrees w hw)))
    have gap := (neutral z hz).same_cut pre samples (neutral 0 zero)
    have lower := M.lower_of_close pre (M.move z) (M.degree (M.move z) a).symm gap
    rw [same] at lower
    rw [hy]
    linarith only [base, room, h10, lower]
  · rw [hz0]
    obtain ⟨g, distance, agree⟩ := M.small a.y small
    have gap := (M.compares h pre bounds ha ha.1 (M.close h pre ha agree)).same_cut pre samples
      (M.compares h pre bounds ha ha.1 (M.close h pre ha (M.agrees a.y ha.1)))
    have lower := M.lower_of_close pre (M.move 0)
      ((M.degree (M.move a.y) a).trans (M.degree g a).symm) gap
    have shift : M.Ψ g (M.cut g a) - M.Ψ (M.move 0) (M.cut g a) ≤
        Real.log (B.q : ℕ) * M.displacement g := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.1 (M.moved_height g (M.cut g a))).1
        (Real.log_nonneg (Nat.one_le_cast.mpr B.q.2.one_lt.le))
      unfold Ψ
      linarith only [hh]
    rw [same] at shift
    linarith only [base, room, lower, shift, distance]

end MovingCuts

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
