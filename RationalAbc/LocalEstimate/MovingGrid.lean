import RationalAbc.LocalEstimate.RankDefects
import RationalAbc.LocalEstimate.PrimeCosts
import RationalAbc.PotentialTop

/-!
# From the cost of a prime shift to the potential of an integer frame

Use the same unit subspaces, degree and indices for rank reduction and
the potential. The motion supplies the value of the height at each
integer point. This identifies the potential in the cost inequalities
with the one bounded by the moving-cut argument.

This connects the readings of project 11, P.M22911 and P.M87996, to
P.M11911 and the construction used in P.M98938. It still needs the
motion, upper control, congruence and Liouville estimates, and a grid
with the required transfers. Each hypothesis appears below.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame

namespace PrimeCosts

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

/-- Supply the remaining structure of the global unit spaces on the same
lattice used by the prime costs. In particular the two degree bounds and
the two summability statements do not enter as separate hypotheses. -/
structure UnitModel (A : PrimeArithmetic) where
  P : Places
  d : Degree P
  step : A.Global → ℝ → P.space
  red : ∀ p, P.space →o (A.W p).M.Sub Unit
  step_eq : ∀ p y u, red p (step y u) = (A.reduce p y).step u
  rank_eq : ∀ p x, val (red p x) = val x
  regular_sup : ∀ x y, P.regular x → P.regular y → P.regular (x ⊔ y)
  regular_inf : ∀ x y, P.regular x → P.regular y → P.regular (x ⊓ y)
  nonpos : ∀ x, P.regular x → d.deg x ≤ 0
  join_loss : ∀ p x y, P.regular x → P.regular y →
    val (red p (x ⊔ y)) - val (red p x ⊔ red p y) ≤ P.defect p x y

namespace UnitModel

variable {A : PrimeArithmetic} (U : UnitModel A)

def units : A.UnitSpaces where
  space := U.P.space
  step := U.step
  red := U.red
  step_eq := U.step_eq
  rank_eq := U.rank_eq
  regular := U.P.regular
  degree := U.d.deg
  regular_sup := U.regular_sup
  regular_inf := U.regular_inf
  nonpos := U.nonpos
  index := U.P.defectIndex
  summable _ _ hx hy := U.d.summable hx hy
  degree_bound _ _ hx hy := U.d.degree_bound hx hy
  join_loss := U.join_loss

variable {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {L : Levels.Geometry A.arithmetic}
  {f : IntegerAtom T → U.P.space}

/-- For a fixed prime and step the motion, heights and expression bounds
work uniformly for all supported directions. -/
structure FrameData (normal : A.GaussianLaws) (B : IntegerFrame (T := T) S J)
    (Q : ℕ) (f : IntegerAtom T → U.P.space) (supports : (T.ι → ℝ≥0) → Prop) where
  motion : MovingCuts B (A.cuts normal U.units.steps) Q f
  control : TopControl motion
  point : (T.ι → ℤ) → U.P.point B.q
  height_eq : ∀ z X, motion.height (motion.move z) X = U.P.height B.q X (point z)
  -- Project 11 · P.M40186 · lines 60–66
  congruence : ∀ z l (u : ℕ) (g b : ℝ) (s : WittCoordIdx T.dep → ℝ≥0),
    InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l → (u : ℤ) ∣ z l → 0 ≤ g → g ≤ Q →
    (∀ β, s β = if slotOf β = l then 1 else 0) →
    cost U.P u (g * √S.κ') (f ⟨z, s, 0, b⟩) (f ⟨0, s, 0, b - g⟩) ≤
      3 * ((S.lam : ℝ) / (Q : ℝ) ^ 2) * J
  -- Project 11 · P.M99090 · lines 50–61
  liouville : ∀ z ω (γ : ℝ) (x y : LatticeExpression (IntegerAtom T)),
    InBox B.q B.cap J Q z → supports ω → (∀ l, ω l = T.τ l ∨ ω l = 0) →
    (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ T.τ l → z l = 0) →
    x.All (B.admissible Q) → y.All (B.admissible Q) → leafCount x + leafCount y ≤ Q →
    (∀ β, x.eval f ≤ f ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval f ⊔ y.eval f) ⊓ f ⟨0, 0, fun β => ω (slotOf β), γ⟩ ≤ y.eval f →
    PrimeCosts.awayDefect U.P B.q (x.eval f) (y.eval f) ≤
      γ * √S.κ' * J * ValuedLattice.rel (x.eval f) (y.eval f) -
        motion.Ψ (motion.move z) (x.eval f) - motion.Ψ (motion.move 0) (y.eval f) +
        (S.lam : ℝ) / (Q : ℝ) ^ 2 * J

variable {U} {normal : A.GaussianLaws} {supports : (T.ι → ℝ≥0) → Prop}

/-- The finite sums in the cost proof are independent of the choice of
directions. Only the Liouville bound needs the support condition. -/
def FrameData.integerPotential (D : U.FrameData normal B Q f supports)
    (model : Levels.LocalModel L) (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (samples : B.HasSamples) {directions : List (T.ι → ℝ≥0)}
    (hs : ∀ ω ∈ directions, supports ω) :
    IntegerPotential B U.units.reduction Q f directions where
  height z := D.motion.height (D.motion.move z)
  cost := cost U.P
  regular a := by rw [D.motion.value a]; exact D.motion.regular _ _
  cost_le m φ X Y h := (cost_bound U.P m φ X Y h).2
  triangle := cost_triangle U.P
  lattice z X Y hX hY := by
    have identity : IntegerFrame.potential (T := T) U.units.reduction B.q
        (fun w => D.motion.height (D.motion.move w)) z = PrimeCosts.potential U.d B.q (D.point z) := by
      funext V
      exact congrArg (fun h => U.d.deg V + Real.log B.q * h) (D.height_eq z V)
    rw [identity]
    exact potential_lattice U.P U.d B.q (D.point z) X Y hX hY
  cost_lattice X Y hX hY := (integer_costs U.P U.d B.q X Y hX hY).2.1
  coprime X Y hX hY := (integer_costs U.P U.d B.q X Y hX hY).2.2
  top := D.control.top A.experiment_eq pre bounds
  atom := D.motion.atom A.experiment_eq model pre bounds samples
  congruence := D.congruence
  liouville z ω γ x y hz hω := D.liouville z ω γ x y hz (hs ω hω)

variable (U normal)

/-- Choose the box before q and m, then choose the atoms before any list
of directions. No arbitrary integer potential is assumed. -/
def MovingGrid : Prop :=
  ∀ {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q),
    ∃ R : IntegerGrid T S J t Q,
      BoxTuple A.experiment_eq R.sample (gridSize (T := T) J t Q ∘ endpoint T Q) ∧
      ∀ (q : Nat.Primes) (m : ℕ) (hm : PrimeStep S J t Q q m),
        (∀ x : GridEdge T Q, (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) → R.step x q m) →
        ∃ f : IntegerAtom T → U.P.space,
          Nonempty (U.FrameData normal (R.toFrame U.units.reduction pre bounds hm f) Q f
            (fun ω => R.direction ω q))

theorem grid_supply (model : Levels.LocalModel L) (grid : U.MovingGrid normal) :
    GridSupply (A.cuts normal U.units.steps) A.experiment_eq := by
  intro T S b C Q J t pre bounds
  obtain ⟨R, box, realize⟩ := grid pre bounds
  refine ⟨R, box, ?_⟩
  intro q m hm edges
  obtain ⟨f, ⟨D⟩⟩ := realize q m hm edges
  refine ⟨f, D.motion.lifted A.experiment_eq pre, ?_⟩
  intro directions dirs
  refine ⟨D.integerPotential model pre bounds ?_ dirs⟩
  exact IntegerFrame.samples_of_box pre bounds box fun α =>
    IntegerGrid.size_lower pre (endpoint T Q α)

theorem sampled_rules_of_moving_grid (model : Levels.LocalModel L)
    (sizes : SizeConstruction (CertifiedSizes A.arithmetic)) (grid : U.MovingGrid normal) :
    RawRuleEstimate sampledLengthModel explicitGrowth :=
  U.units.sampled_rules_of_units normal sizes (U.grid_supply normal model grid)

end UnitModel
end PrimeCosts
end RationalAbcReading.LocalGeometry
