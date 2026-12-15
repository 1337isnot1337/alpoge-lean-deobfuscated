import RationalAbc.NeutralShear
import RationalAbc.RankStability

/-!
# Moving a cut without changing its integer level

A motion moves both the sample tuple and the global filtration.
Its sample need only agree with the intended shear outside an
exceptional event. Two motions realizing the same shear give cuts
close to the same local test at the same integer level. When the
weights are neutral, this also works for different shears.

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

-- Project 11 · P.M97351 · lines 142, 157–160, 170–190, 229–247
-- Project 11 · P.M12104 · lines 43–55
-- The motion space records the evaluations of the action used here.
-- The radius is the distance to the fixed origin. The displacement
-- compares the original point with its image under a given motion.
structure MovingCuts (B : IntegerFrame (T := T) S J) (H : CutGeometry D) (Q : ℕ)
    (f : IntegerAtom T → D.carrier) where
  Motion : Type
  move : (T.ι → ℤ) → Motion
  tuple : Motion → Label T.dep → A.Ω → ℤ
  rep : Motion → IntegerAtom T → A.Global
  level : IntegerAtom T → ℤ
  cut : Motion → IntegerAtom T → D.carrier
  height : Motion → D.carrier → ℝ
  radius : ℝ
  displacement : Motion → ℝ
  radius_nonneg : 0 ≤ radius
  radius_bound : Real.log (B.q : ℕ) * radius ≤ (Q : ℝ) ^ 8 * S.lam * J
  agrees : ∀ z, InBox B.q B.cap J Q z →
    Agrees A (tuple (move z)) (shearInteger z B.Z) (tolerance J)
  small : ∀ z, SmallPoint B.q B.cap J Q z → ∃ g,
    Real.log (B.q : ℕ) * displacement g ≤ (S.lam : ℝ) / (Q : ℝ) ^ 10 * J ∧
    Agrees A (tuple g) (shearInteger z B.Z) (tolerance J)
  step : ∀ g a, cut g a = H.step (rep g a) (level a)
  value : ∀ a, f a = cut (move a.y) a
  regular : ∀ g a, D.regular (cut g a)
  degree : ∀ g a, D.degree (cut g a) = D.degree (cut (move 0) a)
  degree_bound : ∀ a, B.admissible Q a → -D.degree (cut (move 0) a) ≤ J ^ 2
  level_bounds : ∀ a : IntegerAtom T, a.β * √S.κ' ≤ level a ∧
    (level a : ℝ) ≤ a.β * √S.κ' + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4)
  -- Project 11 · P.M40161 · lines 103–106
  moved : ∀ g a, B.admissible Q a →
    CloseOn S (tuple g) (weights T.dep a.s a.t) (rep g a)
      ((S.lam : ℝ) / (Q : ℝ) ^ 60) (100 * tolerance J) (J ^ 6)
  base : ∀ a, B.admissible Q a →
    -((S.lam : ℝ) / (Q : ℝ) ^ 4 * J) ≤ D.degree (cut (move 0) a) +
      Real.log (B.q : ℕ) * height (move 0) (cut (move 0) a)
  invariant : ∀ g a, height g (cut g a) = height (move 0) (cut (move 0) a)
  lipschitz : ∀ g X Y, |height g X - height g Y| ≤ √(rankGap D.rank X Y) * radius
  moved_height : ∀ g X, |height (move 0) X - height g X| ≤ displacement g

namespace MovingCuts

variable (M : MovingCuts B H Q f)

-- Project 11 · P.M72146 · lines 171–178
theorem close (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) {a : IntegerAtom T} (ha : B.admissible Q a)
    {g : M.Motion} {z : T.ι → ℤ}
    (agree : Agrees A (M.tuple g) (shearInteger z B.Z) (tolerance J)) :
    CloseOn S (shearInteger z B.Z) (weights T.dep a.s a.t) (M.rep g a)
      ((S.lam : ℝ) / (Q : ℝ) ^ 52) (90 * tolerance J) (J ^ 6) := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  refine (M.moved g a ha).change_frame h agree ?_ ?_
  · exact div_le_div_of_nonneg_left S.lam.coe_nonneg (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  · linarith [show 0 ≤ tolerance J by unfold tolerance; positivity]

include M in
theorem lifted (h : fromArithmetic A = Coordinates.experiment) (pre : Preconditions S b C J t Q) :
    B.LiftedAtoms H Q f := by
  intro a ha
  obtain ⟨lo, hi⟩ := M.level_bounds a
  refine ⟨M.rep (M.move a.y) a, M.level a, (M.value a).trans (M.step _ _), ?_, ?_, lo, hi,
    M.close h pre ha (M.agrees a.y ha.1)⟩
  · rw [M.value]
    exact M.regular _ _
  · rw [M.value, M.degree]
    exact M.degree_bound a ha

-- Project 11 · P.M72146 · lines 180–199
theorem compares (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    {a : IntegerAtom T} (ha : B.admissible Q a) {g : M.Motion} {z : T.ι → ℤ}
    (hz : InBox B.q B.cap J Q z)
    (close : CloseOn S (shearInteger z B.Z) (weights T.dep a.s a.t) (M.rep g a)
      ((S.lam : ℝ) / (Q : ℝ) ^ 52) (90 * tolerance J) (J ^ 6)) :
    B.Approximates D (M.cut g a) (B.atLevel (G := G) {a with y := z} (M.level a))
      (1 / (Q : ℝ) ^ 32) 3 := by
  have lift : B.LiftAt H Q {a with y := z} (M.level a) (M.cut g a) :=
    ⟨M.rep g a, M.step _ _, M.regular _ _, by rw [M.degree]; exact M.degree_bound a ha, close⟩
  simpa using lift.approximates (x := {a with y := z}) (l := M.level a) h pre bounds
    ⟨hz, ha.2⟩ (M.level a) 0 (by simp)

end MovingCuts

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
