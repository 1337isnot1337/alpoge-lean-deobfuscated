import RationalAbc.LocalEstimate.LiouvillePairing
import RationalAbc.LocalEstimate.MovingGrid

/-!
# How much room is left for the Liouville error?

Project 11, P.M99090:17–20,34–127. A supported direction supplies a point
and comparison filtrations. A condition on a meet gives a separation
at the integer level. The cost of rounding this level is at most
2 λ J / Q⁴, since the directed relative rank lies between 0 and 1.

The arithmetic data still have to provide the point, the approximants
and their bounds. The argument derives the final inequality on the
defect away from q and packages it with the other frame hypotheses.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
namespace PrimeCosts

variable {A : PrimeArithmetic} {U : UnitModel A} {normal : A.GaussianLaws}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {f : IntegerAtom T → U.P.space}
  {supports : (T.ι → ℝ≥0) → Prop}

-- P.M99090:17–20
theorem rel_unit {L : Type} [CompleteValuedLattice L] (hm : totalValue L = 1) (X Y : L) :
    0 ≤ ValuedLattice.rel X Y ∧ ValuedLattice.rel X Y ≤ 1 :=
  ⟨sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left),
    (sub_le_self _ (LatticeFiltration.val_nonneg _)).trans
      ((LatticeFiltration.val_le_total _).trans_eq hm)⟩

-- P.M99090:34–48. The weakest allowance λ / Q⁶⁰ still covers a unit.
theorem liouville_budget (pre : Preconditions S b C J t Q) :
    4 + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 3 * J) + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 10 * J) +
      (S.lam : ℝ) / (Q : ℝ) ^ 10 * J +
      J * (2 * ((S.lam : ℝ) / (Q : ℝ) ^ 60) + 1 + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 10)) +
      2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) * J ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 * J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have pos : 0 < (Q : ℝ) := by linarith
  have one : (1 : ℝ) ≤ Q := by linarith
  have big : 1 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    rw [one_le_div (by positivity), pre.num.lam]
    have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
    have hb := pre.scale.b_large
    exact (pow_le_pow_right₀ one (by norm_num : 60 ≤ 200)).trans
      (pre.power.trans ((le_self_pow₀ ht (by omega : b ≠ 0)).trans (Nat.le_ceil _)))
  have ratio (i j : ℕ) (hij : i < j) :
      100 * ((S.lam : ℝ) / (Q : ℝ) ^ j) ≤ (S.lam : ℝ) / (Q : ℝ) ^ i := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have le : 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := by
      apply (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (Q : ℝ) ^ i)).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ one hij
    linarith only [mul_le_mul_of_nonneg_left le S.lam.coe_nonneg]
  have sum : 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 3) + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) +
      5 * ((S.lam : ℝ) / (Q : ℝ) ^ 10) + 7 * ((S.lam : ℝ) / (Q : ℝ) ^ 60) ≤
        (S.lam : ℝ) / (Q : ℝ) ^ 2 := by
    linarith only [ratio 2 3 (by decide), ratio 3 4 (by decide), ratio 4 10 (by decide),
      ratio 10 60 (by decide), big]
  have hJ : 0 ≤ J := by linarith [pre.scale.J_large]
  linarith only [pre.scale.J_large, mul_le_mul_of_nonneg_right sum hJ,
    mul_le_mul_of_nonneg_right big hJ]

/-- P.M99090:61–111. X and Y are the two evaluated expressions, W is
the space at the chosen integer level l of x. The lower bound holds
for all T. We use it on Y and on R, which models the inverse translate of X. -/
structure DirectionData (P : Places) (d : Degree P) (q : Nat.Primes)
    (base moved : P.point q) (X Y W : P.space) (l : ℤ) (J lam : ℝ) (Q : ℕ) where
  p : P.point q
  x : LatticeFiltration P.space
  y : LatticeFiltration P.space
  z : LatticeFiltration P.space
  R : P.space
  level : x.step l = W
  inside : X ≤ y.step 0
  near : dist x y ≤ lam / (Q : ℝ) ^ 10
  motion : dist z x ≤ 2 * (lam / (Q : ℝ) ^ 60) + 1
  same : z.firstMoment = x.firstMoment
  upper : ∀ T, T = X ⊔ Y ∨ T = X ⊓ Y →
    potential d q p T ≤ J * centeredPairing T x + lam / (Q : ℝ) ^ 3 * J
  lower : ∀ T, potential d q base T + J * centeredPairing T x - lam / (Q : ℝ) ^ 10 * J ≤ potential d q p T
  pull : centeredPairing R x = centeredPairing X z
  transfer : potential d q base R = potential d q moved X
  loss : potential d q p R ≤ potential d q p X + lam / (Q : ℝ) ^ 10 * J

-- P.M99090:105–127
theorem DirectionData.bound (pre : Preconditions S b C J t Q)
    {P : Places} {d : Degree P} {q : Nat.Primes} {base moved : P.point q}
    {X Y W : P.space} {l : ℤ} {γ : ℝ}
    (D : DirectionData P d q base moved X Y W l J S.lam Q)
    (mass : totalValue P.space = 1) (hX : P.regular X) (hY : P.regular Y)
    (sep : (X ⊔ Y) ⊓ W ≤ Y)
    (rounding : (l : ℝ) ≤ γ * √S.κ' + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4)) :
    awayDefect P q X Y ≤ γ * √S.κ' * J * ValuedLattice.rel X Y - potential d q moved X -
      potential d q base Y + (S.lam : ℝ) / (Q : ℝ) ^ 2 * J := by
  have hJ : 0 ≤ J := by linarith [pre.scale.J_large]
  have cut : (X ⊔ Y) ⊓ D.x.step l ≤ Y := by rwa [D.level]
  have h := away_defect_of_pairings d mass hX hY hJ D.same cut D.inside
    D.upper D.lower D.pull D.transfer D.loss
  obtain ⟨h₀, h₁⟩ := rel_unit mass X Y
  have rounded := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rounding hJ) h₀
  have error := mul_le_of_le_one_right
    (show 0 ≤ 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) * J by positivity) h₁
  have close := mul_le_mul_of_nonneg_left
    (add_le_add D.motion (mul_le_mul_of_nonneg_left D.near zero_le_two)) hJ
  linarith only [h, rounded, error, close, liouville_budget pre]


open Preliminary.Selection.IntegerFrame

/-- Assemble the actual integer-frame input, keeping the separate
congruence hypothesis from P.M40186 visible. The comparison data may be
chosen after z, the direction, the threshold and the two expressions. -/
def UnitModel.frame_of_directions
    (pre : Preconditions S b C J t Q) (mass : totalValue U.P.space = 1)
    (M : MovingCuts B (A.cuts normal U.units.steps) Q f)
    (control : TopControl M)
    (point : (T.ι → ℤ) → U.P.point B.q)
    (height_eq : ∀ z X, M.height (M.move z) X = U.P.height B.q X (point z))
    (congruence : ∀ z l (u : ℕ) (g b : ℝ) (s : WittCoordIdx T.dep → ℝ≥0),
      InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l → (u : ℤ) ∣ z l → 0 ≤ g → g ≤ Q →
      (∀ β, s β = if slotOf β = l then 1 else 0) →
      cost U.P u (g * √S.κ') (f ⟨z, s, 0, b⟩) (f ⟨0, s, 0, b - g⟩) ≤
        3 * ((S.lam : ℝ) / (Q : ℝ) ^ 2) * J)
    (compare : ∀ z ω (γ : ℝ) (x y : LatticeExpression (IntegerAtom T)),
      InBox B.q B.cap J Q z → supports ω → (∀ l, ω l = T.τ l ∨ ω l = 0) →
      (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ T.τ l → z l = 0) →
      x.All (B.admissible Q) → y.All (B.admissible Q) → leafCount x + leafCount y ≤ Q →
      (∀ β, x.eval f ≤ f ⟨0, 0, Pi.single β 1, 0⟩) →
      let a : IntegerAtom T := ⟨0, 0, fun β => ω (slotOf β), γ⟩
      Nonempty (DirectionData U.P U.d B.q (point 0) (point z) (x.eval f) (y.eval f)
        (f a) (M.level a) J S.lam Q)) :
    U.FrameData normal B Q f supports where
  motion := M
  control := control
  point := point
  height_eq := height_eq
  congruence := congruence
  liouville := by
    intro z ω γ x y hz hω ht h1 he hx hy hw hsub sep
    obtain ⟨D⟩ := compare z ω γ x y hz hω ht h1 he hx hy hw hsub
    let a : IntegerAtom T := ⟨0, 0, fun β => ω (slotOf β), γ⟩
    have regular (e : LatticeExpression (IntegerAtom T)) : U.P.regular (e.eval f) := by
      induction e with
      | atom v =>
        change U.P.regular (f v)
        rw [M.value v]
        exact M.regular _ _
      | sup _ _ hl hr => exact U.regular_sup _ _ hl hr
      | inf _ _ hl hr => exact U.regular_inf _ _ hl hr
    have psi (v : T.ι → ℤ) (X : U.P.space) :
        M.Ψ (M.move v) X = PrimeCosts.potential U.d B.q (point v) X :=
      congrArg (fun h => U.d.deg X + Real.log B.q * h) (height_eq v X)
    have h := D.bound (γ := γ) pre mass (regular x) (regular y) sep (M.level_bounds a).2
    rw [← psi z (x.eval f), ← psi 0 (y.eval f)] at h
    exact h

end PrimeCosts
end RationalAbcReading.LocalGeometry
