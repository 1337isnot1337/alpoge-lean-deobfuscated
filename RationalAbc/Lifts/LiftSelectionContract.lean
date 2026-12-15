import RationalAbc.Lifts.MetricCone
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lift selection and compatible lift towers

Reading edition of Alpöge–Anonymous–Claude, Project 11.

* `P.M40786`, lines 23–38, gives the monotonicity of the two lift estimates.
* `P.M40786`, lines 44–64, defines the simultaneous prime-selection contract.
* `P.M62188`, lines 12–48, relates finite lift data to an infinite lift tower.
* `P.M62188`, lines 50–94, constructs the local comparison certificate.
* `P.M62188`, lines 96–104, transports the certificate along an isometry.
* `P.M62188`, lines 106–121, assembles the compatible local families.

The arithmetic structures and the local construction results from the
imported Project 11 modules are explicit parameters. The selection contract
retains the dependent prime family, the exceptional set, and the individual
coordinate comparisons.
-/

open Filter Set
open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

/-! ## Growth of the lift exponent -/

/-- The exponent obtained by doubling the preceding exponent and adding
the fixed loss of 1729. -/
def liftExponent : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * liftExponent j + 1729

@[simp]
theorem liftExponent_zero : liftExponent 0 = 0 := rfl

theorem liftExponent_succ (j : ℕ) :
    liftExponent (j + 1) = 2 * liftExponent j + 1729 := rfl

/-- Adding the fixed loss converts the recurrence into geometric growth. -/
theorem liftExponent_add (j : ℕ) :
    liftExponent j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => norm_num [liftExponent]
  | succ j ih =>
      rw [liftExponent_succ, pow_succ]
      nlinarith

/-! ## Eventual estimates -/

/-- Scale data for the two eventual lift estimates. -/
structure SelectionScales where
  Scale : Type
  along : Filter Scale
  radius : Scale → ℕ → ℝ
  lam : Scale → ℝ
  radius_antitone : ∀ᶠ s in along, Antitone (radius s)
  one_le_lam : ∀ᶠ s in along, 1 ≤ lam s

namespace SelectionScales

-- Project 11 · P.M40786 · lines 23–26
/-- Decreasing the radius index and increasing the power index relax
both bounds on a common eventual set. -/
theorem eventually_bounds_mono (S : SelectionScales)
    {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') :
    ∀ᶠ s in S.along,
      S.radius s a ≤ S.radius s a' ∧ S.lam s ^ c ≤ S.lam s ^ c' := by
  filter_upwards [S.radius_antitone, S.one_le_lam] with s hr hlam
  exact ⟨hr ha, pow_le_pow_right₀ hlam hc⟩

end SelectionScales

/-- The requests include the auxiliary objects and their admissibility
proofs. A response has a size constraint and two approximation bounds. -/
structure LiftEstimateProblem where
  Request : Type
  Response : Request → Type
  size : ∀ r, Response r → ℝ → Prop
  approximation : ∀ r, Response r → ℝ → ℝ → Prop
  size_mono : ∀ {r} {y : Response r} {u u' : ℝ},
    size r y u → u ≤ u' → size r y u'
  approximation_mono : ∀ {r} {y : Response r} {u u' r₁ r₂ : ℝ},
    approximation r y u r₁ → u ≤ u' → r₁ ≤ r₂ →
      approximation r y u' r₂

/-- The second estimate keeps its approximation condition fixed as
the permitted size increases. -/
structure PrescribedEstimateProblem where
  Request : Type
  Response : Request → Type
  size : ∀ r, Response r → ℝ → Prop
  approximation : ∀ r, Response r → Prop
  size_mono : ∀ {r} {y : Response r} {u u' : ℝ},
    size r y u → u ≤ u' → size r y u'

/-- The two families of estimate problems associated with fixed
arithmetic data. -/
structure LiftEstimateData (S : SelectionScales) where
  unrestricted : S.Scale → ℕ → ℕ → ℕ → LiftEstimateProblem
  prescribed : S.Scale → ℕ → ℕ → ℝ → ℕ → ℕ → PrescribedEstimateProblem

variable {S : SelectionScales}

-- Project 11 · P.M40786 · lines 28–32
/-- The eventual lift estimate with two radius bounds. -/
def LiftEstimate (d : LiftEstimateData S) (n C₀ j a c : ℕ) : Prop :=
  ∀ᶠ s in S.along,
    ∀ r : (d.unrestricted s n C₀ j).Request,
      ∃ y : (d.unrestricted s n C₀ j).Response r,
        (d.unrestricted s n C₀ j).size r y (S.lam s ^ c) ∧
        (d.unrestricted s n C₀ j).approximation r y
          (S.radius s a) (S.radius s a)

-- Project 11 · P.M40786 · lines 28–32
/-- The same response works after both bounds are relaxed. -/
theorem LiftEstimate.mono {d : LiftEstimateData S} {n C₀ j a a' c c' : ℕ}
    (h : LiftEstimate d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    LiftEstimate d n C₀ j a' c' := by
  unfold LiftEstimate at h ⊢
  filter_upwards [h, S.eventually_bounds_mono ha hc] with s H m
  intro r
  obtain ⟨y, hy, hl⟩ := H r
  exact ⟨y, (d.unrestricted s n C₀ j).size_mono hy m.2,
    (d.unrestricted s n C₀ j).approximation_mono hl m.1 m.1⟩

-- Project 11 · P.M40786 · lines 34–38
/-- The eventual estimate with prescribed data and a fixed radius index. -/
def PrescribedLiftEstimate (d : LiftEstimateData S)
    (n C₀ : ℕ) (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s in S.along,
    ∀ r : (d.prescribed s n C₀ C₁ j a).Request,
      ∃ y : (d.prescribed s n C₀ C₁ j a).Response r,
        (d.prescribed s n C₀ C₁ j a).size r y (S.lam s ^ c) ∧
        (d.prescribed s n C₀ C₁ j a).approximation r y

-- Project 11 · P.M40786 · lines 34–38
/-- Increasing the power index preserves the prescribed estimate. -/
theorem PrescribedLiftEstimate.mono {d : LiftEstimateData S}
    {n C₀ : ℕ} {C₁ : ℝ} {j a c c' : ℕ}
    (h : PrescribedLiftEstimate d n C₀ C₁ j a c) (hc : c ≤ c') :
    PrescribedLiftEstimate d n C₀ C₁ j a c' := by
  unfold PrescribedLiftEstimate at h ⊢
  filter_upwards [h, S.eventually_bounds_mono (le_refl a) hc] with s H m
  intro r
  obtain ⟨y, hy, hl⟩ := H r
  exact ⟨y, (d.prescribed s n C₀ C₁ j a).size_mono hy m.2, hl⟩

/-! ## Arithmetic and local family interfaces -/

/-- The endpoint functions and arithmetic tests used by lift selection. -/
structure LiftParameters where
  Index : Type
  Test : Type
  lo : ℝ → ℝ → ℝ
  hi : ℝ → ℝ → ℝ
  inflation : ℝ → ℝ
  admissible : ∀ {p : ℕ} [NeZero p] {n : ℕ},
    (Index → ZMod (p ^ n)) → Prop
  integerAdmissible : ℝ → ℝ → (Index → ℤ) → Prop
  respects : Setoid Index → Finset Test → Prop
  discrepancy : Finset Test → (Index → Prop) → ℝ

namespace LiftParameters

/-- The open interval associated with a single scale. -/
def band (M : LiftParameters) (η l : ℝ) : Set ℝ :=
  Set.Ioo (M.lo η l) (M.hi η l)

/-- Ordered scales have disjoint open bands. -/
def Separated (M : LiftParameters) (η : ℝ) (Λ : Finset ℝ) : Prop :=
  ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → M.hi η l ≤ M.lo η l'

end LiftParameters

/-- The metric space in which a local family takes its values. -/
structure LiftSpace where
  Point : Type
  [metric : MetricSpace Point]

attribute [instance] LiftSpace.metric

/-- A local family acts on finite collections of residue maps and
nonnegative coordinate coefficients. -/
structure LocalLiftFamily (M : LiftParameters) (p : ℕ) [NeZero p]
    (W : LiftSpace) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ],
    (σ → M.Index → ZMod (p ^ n)) →
    (σ × (↥Λ × Fin n) → ℝ≥0) → W.Point

namespace LocalLiftFamily

variable {M : LiftParameters} {p : ℕ} [NeZero p]
    {W : LiftSpace} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

open Classical in
/-- Evaluate one coordinate using a singleton collection of residue maps. -/
def coordinate (F : LocalLiftFamily M p W n η Λ)
    (l : Λ) (j : Fin n) (E : M.Index → ZMod (p ^ n)) : W.Point :=
  F.comb (fun _ : Unit => E)
    (fun q => if q.2 = (l, j) then 1 else 0)

end LocalLiftFamily

/-- Each prime supplies a nonzero natural modulus. -/
private theorem prime_ne_zero (p : Nat.Primes) : NeZero (p : ℕ) :=
  ⟨p.property.ne_zero⟩

local instance primeNeZero (p : Nat.Primes) : NeZero (p : ℕ) :=
  prime_ne_zero p

/-- Global filtered objects and their local realizations. -/
structure LiftArithmetic (M : LiftParameters) where
  Object : Type
  Step : Type
  [stepLE : LE Step]
  [stepOrder : BoundedOrder Step]
  residue : Nat.Primes → LiftSpace
  integral : Object → Prop
  degree : Object → ℝ
  step : Object → ℝ → Step
  realize : ∀ p : Nat.Primes, Object → (residue p).Point
  regular : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
    LocalLiftFamily M (p : ℕ) (residue p) n η Λ → Prop

attribute [instance] LiftArithmetic.stepLE LiftArithmetic.stepOrder

/-- The global size functional used in the selection inequality. -/
structure LiftCost {M : LiftParameters} (A : LiftArithmetic M) where
  D : A.Object → ℝ

/-! ## Simultaneous prime selection -/

-- Project 11 · P.M40786 · lines 44–64
open Classical in
/-- For every separated set of scales, choose one regular family at each
prime in the prescribed interval. Each family must satisfy `Q`.

For every coordinate and admissible integer map, a single global object
must approximate the selected families outside a small exceptional set.
The global object and exceptional set may depend on Λ, the coordinate, z and L. -/
def PrimeSelectionContract {M : LiftParameters} {A : LiftArithmetic M}
    (d : LiftCost A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      LocalLiftFamily M (p : ℕ) (A.residue p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
  ∀ Λ : Finset ℝ,
    (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      M.hi (t⁻¹ ^ 2) l ≤ M.lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes,
        J ^ C₀ ≤ ((p : ℕ) : ℝ) →
        ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀ →
        LocalLiftFamily M (p : ℕ) (A.residue p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h',
        A.regular p n (t⁻¹ ^ 2) Λ (𝒥 p h h') ∧
        Q p n (t⁻¹ ^ 2) Λ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : M.Index → ℤ),
        (C : ℝ) * t ≤ z → z ≤ C₁ * J → M.integerAdmissible J z L →
        ∃ (y : A.Object) (exceptional : Finset ℕ),
          A.integral y ∧
          A.degree y = 0 ∧
          A.step y (t + 2) = ⊥ ∧
          A.step y (-(t + 2)) = ⊤ ∧
          d.D y ≤
            (1 + 3 / Real.sqrt t) * ((j : ℕ) + 1 : ℝ) *
              M.lo (t⁻¹ ^ 2) l * M.inflation (t⁻¹ ^ 2) * z + t ^ C ∧
          (exceptional.card : ℝ) ≤
            t⁻¹ ^ 5 *
              (((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter
                Nat.Prime).card : ℝ) ∧
          ∀ (p : Nat.Primes)
            (h : J ^ C₀ ≤ ((p : ℕ) : ℝ))
            (h' : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀),
            (p : ℕ) ∉ exceptional →
            ∀ (E : M.Index → ZMod ((p : ℕ) ^ n)) (I : Finset M.Test),
              M.admissible (p := (p : ℕ)) (n := n) E →
              M.respects (Setoid.ker E) I →
              M.respects (Setoid.ker L) I →
              M.discrepancy I
                (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) ≤ J⁻¹ ^ 4 →
              dist (A.realize p y)
                ((𝒥 p h h').comb (fun _ : Unit => E)
                  (fun q => if q.2 = (l, j) then 1 else 0)) ≤
                2 * t⁻¹ ^ 5

/-! ## Local lift towers -/

/-- Numerical conditions for a single local lift. -/
structure LocalLiftParameters (p : ℕ) (η l : ℝ) : Prop where
  prime_lower : 7 ≤ p
  eta_pos : 0 < η
  eta_upper : η < 1 / 4
  scale_lower : 2 ≤ l
  scale_upper : 2 * l ≤ (p : ℝ)

/-- The local arithmetic data used in the tower construction.

`Strong` records the finite construction before restriction to the
conditions required by a lift. `Finite` records the restricted conditions.
The map `up` evaluates a tower level at a finite modulus. -/
structure LiftTowerTheory (M : LiftParameters) (p : ℕ) [NeZero p] where
  Data : LiftSpace → Type
  Tower : ∀ {W : LiftSpace}, Data W → ℝ → ℝ → Type
  up : ∀ {W : LiftSpace} {D : Data W} {η l : ℝ},
    Tower D η l → ℕ → (n : ℕ) → (M.Index → ZMod (p ^ n)) → W.Point
  Strong : ∀ {W : LiftSpace}, Data W → (n : ℕ) → ℝ → ℝ →
    (ℕ → (M.Index → ZMod (p ^ n)) → W.Point) → Prop
  Finite : ∀ (W : LiftSpace) (n : ℕ), ℝ → ℝ →
    (ℕ → (M.Index → ZMod (p ^ n)) → W.Point) → Prop
  restrict : ∀ {W : LiftSpace} {D : Data W} {n : ℕ} {η l : ℝ}
    {G : ℕ → (M.Index → ZMod (p ^ n)) → W.Point},
    Strong D n η l G → LocalLiftParameters p η l → Finite W n l η G
  regular : ∀ {W : LiftSpace} {n : ℕ} {η : ℝ} {Λ : Finset ℝ},
    LocalLiftFamily M p W n η Λ → Prop

variable {M : LiftParameters} {p : ℕ} [Fact p.Prime] [NeZero p]

/-- Finite data before restriction to the lift conditions. -/
structure ConstructedLift (T : LiftTowerTheory M p)
    {W : LiftSpace} (D : T.Data W) (n : ℕ) (η l : ℝ) where
  G : ℕ → (M.Index → ZMod (p ^ n)) → W.Point
  strong : T.Strong D n η l G

/-- A finite lift with its coordinate maps. -/
structure FiniteLift (T : LiftTowerTheory M p)
    (W : LiftSpace) (n : ℕ) (l η : ℝ) where
  G : ℕ → (M.Index → ZMod (p ^ n)) → W.Point
  conditions : T.Finite W n l η G

-- Project 11 · P.M62188 · lines 12–43
/-- Restrict a constructed lift without changing any coordinate map. -/
private def restrictConstructedLift {T : LiftTowerTheory M p}
    {W : LiftSpace} {D : T.Data W} {n : ℕ} {η l : ℝ}
    (B : ConstructedLift T D n η l) (h : LocalLiftParameters p η l) :
    FiniteLift T W n l η where
  G := B.G
  conditions := T.restrict B.strong h

/-- A finite lift in an auxiliary space with an isometric realization
in the requested space. -/
structure RealizedLift (T : LiftTowerTheory M p)
    (W : LiftSpace) (n : ℕ) (l η : ℝ) where
  auxiliary : LiftSpace
  realize : auxiliary.Point → W.Point
  isometry : Isometry realize
  lift : FiniteLift T auxiliary n l η

-- Project 11 · P.M62188 · lines 46–48
/-- All finite coordinate maps arise from one tower over the same data. -/
def TowerCompatible {T : LiftTowerTheory M p}
    {W : LiftSpace} {n : ℕ} {η l : ℝ}
    (S : RealizedLift T W n l η) : Prop :=
  ∃ (D : T.Data S.auxiliary) (L : T.Tower D η l),
    ∀ j, S.lift.G j = T.up L j n

/-! ## The open union of scale intervals -/

-- Project 11 · P.M62188 · line 50
/-- The union of the open bands indexed by the finite scale set. -/
def liftBandUnion (M : LiftParameters) (η : ℝ) (Λ : Finset ℝ) : Set ℝ :=
  ⋃ l ∈ Λ, M.band η l

-- Project 11 · P.M62188 · line 52
theorem isOpen_liftBandUnion {η : ℝ} {Λ : Finset ℝ} :
    IsOpen (liftBandUnion M η Λ) := by
  unfold liftBandUnion LiftParameters.band
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

-- Project 11 · P.M62188 · lines 54–55
theorem liftBandUnion_subset {η : ℝ} {Λ : Finset ℝ} {U : Set ℝ}
    (hI : ∀ l ∈ Λ, M.band η l ⊆ U) :
    liftBandUnion M η Λ ⊆ U := by
  exact Set.iUnion₂_subset hI

/-- The endpoint and mass facts used in the local comparison argument. -/
structure LiftBandTheory (M : LiftParameters) (p : ℕ) where
  region : Set ℝ
  mass : ℝ → ℝ → ℝ
  lower_pos : ∀ {η l : ℝ}, LocalLiftParameters p η l → 0 < M.lo η l
  endpoints : ∀ {η l : ℝ}, LocalLiftParameters p η l → M.lo η l < M.hi η l
  mass_pos : ∀ {η l : ℝ}, 0 < M.lo η l → M.lo η l < M.hi η l →
    0 < mass η l

namespace LiftBandTheory

variable {B : LiftBandTheory M p} {η : ℝ} {Λ : Finset ℝ}

/-- The total mass of the scale bands. -/
def totalMass (B : LiftBandTheory M p) (η : ℝ) (Λ : Finset ℝ) : ℝ :=
  ∑ l ∈ Λ, B.mass η l

-- Project 11 · P.M62188 · lines 57–63
theorem totalMass_pos (B : LiftBandTheory M p)
    (h : ∀ l ∈ Λ, LocalLiftParameters p η l) (hne : Λ.Nonempty) :
    0 < B.totalMass η Λ := by
  unfold totalMass
  refine Finset.sum_pos (fun l hl => ?_) hne
  exact B.mass_pos (B.lower_pos (h l hl)) (B.endpoints (h l hl))

end LiftBandTheory

open Classical in
/-- The nonnegative identity function restricted to the scale bands. -/
def liftBandProfile (M : LiftParameters) (η : ℝ) (Λ : Finset ℝ) :
    ℝ → ℝ≥0 :=
  (liftBandUnion M η Λ).indicator Real.toNNReal

/-- The geometric and numerical conditions on the band profile. -/
structure AdmissibleBandProfile (B : LiftBandTheory M p)
    (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0) : Prop where
  open_union : IsOpen (liftBandUnion M η Λ)
  supported : liftBandUnion M η Λ ⊆ B.region
  bounded : ∀ μ, liftBandProfile M η Λ μ ≤ lam
  positive : 0 < B.totalMass η Λ

-- Project 11 · P.M62188 · lines 65–73
private theorem admissibleBandProfile {B : LiftBandTheory M p}
    {η : ℝ} {Λ : Finset ℝ}
    (h : ∀ l ∈ Λ, LocalLiftParameters p η l)
    (hne : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, M.band η l ⊆ B.region)
    {lam : ℝ≥0} (hl : ∀ l ∈ Λ, M.hi η l ≤ (lam : ℝ)) :
    AdmissibleBandProfile B η Λ lam := by
  classical
  refine ⟨isOpen_liftBandUnion, liftBandUnion_subset hI, ?_,
    B.totalMass_pos h hne⟩
  intro μ
  by_cases hμ : μ ∈ liftBandUnion M η Λ
  · rw [liftBandProfile, Set.indicator_of_mem hμ]
    obtain ⟨l, hΛ, hband⟩ := Set.mem_iUnion₂.mp hμ
    have hle : μ ≤ (lam : ℝ) := hband.2.le.trans (hl l hΛ)
    exact Real.toNNReal_le_iff_le_coe.mpr hle
  · rw [liftBandProfile, Set.indicator_of_notMem hμ]
    exact bot_le

/-! ## Local comparison certificates -/

/-- The comparison data for a local family.

The center represents the comparison object. Its calibration and exactness
depend on the scale parameters. The squared-distance bound applies to
every admissible residue map and coefficient array. -/
structure LiftComparisonTheory (M : LiftParameters) (p : ℕ) [NeZero p]
    extends LiftBandTheory M p where
  calibrated : ∀ (W : LiftSpace) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
    ℝ≥0 → W.Point → Prop
  exactAt : ∀ (W : LiftSpace) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
    ℝ≥0 → W.Point → Prop
  bound : ∀ (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ℝ≥0 →
    (M.Index → ZMod (p ^ n)) → (Unit × (↥Λ × Fin n) → ℝ≥0) → ℝ

/-- The comparison estimate at a specified center. -/
def LiftComparisonBound (B : LiftComparisonTheory M p)
    {W : LiftSpace} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    (F : LocalLiftFamily M p W n η Λ) (lam : ℝ≥0) (ζ : W.Point) : Prop :=
  ∀ (E : M.Index → ZMod (p ^ n)) (a : Unit × (↥Λ × Fin n) → ℝ≥0),
    M.admissible (p := p) (n := n) E →
    dist (F.comb (fun _ : Unit => E) a) ζ ^ 2 ≤ B.bound n η Λ lam E a

-- Project 11 · P.M62188 · lines 75–94
/-- A comparison certificate exists for every admissible upper endpoint
bound and every nonempty family of supported scale bands. -/
def LocalComparison (B : LiftComparisonTheory M p)
    {W : LiftSpace} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    (F : LocalLiftFamily M p W n η Λ) : Prop :=
  Λ.Nonempty →
  (∀ l ∈ Λ, M.band η l ⊆ B.region) →
  ∀ lam : ℝ≥0, (∀ l ∈ Λ, M.hi η l ≤ (lam : ℝ)) →
    ∃ ζ : W.Point,
      B.calibrated W n η Λ lam ζ ∧
      B.exactAt W n η Λ lam ζ ∧
      LiftComparisonBound B F lam ζ

/-- A reference construction on an auxiliary space.

The reference coordinates agree with tower coordinates. The profile
construction supplies a calibrated exact center. The comparison estimate
uses the agreement of all individual coordinates. -/
structure DenseLiftComparison (T : LiftTowerTheory M p)
    (B : LiftComparisonTheory M p) {W : LiftSpace} (D : T.Data W) where
  reference : ∀ (η l : ℝ) (n : ℕ),
    ℕ → (M.Index → ZMod (p ^ n)) → W.Point
  link : ∀ {η l : ℝ} {n : ℕ},
    LocalLiftParameters p η l → M.band η l ⊆ B.region →
    ∀ (L : T.Tower D η l) (j : Fin n) (E : M.Index → ZMod (p ^ n)),
      M.admissible (p := p) (n := n) E →
      reference η l n (j.val + 1) E = T.up L (j.val + 1) n E
  center : ∀ (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0),
    AdmissibleBandProfile B.toLiftBandTheory η Λ lam → W.Point
  calibration : ∀ (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (h : AdmissibleBandProfile B.toLiftBandTheory η Λ lam),
    M.Separated η Λ →
    B.calibrated W n η Λ lam (center n η Λ lam h)
  exactness : ∀ (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (h : AdmissibleBandProfile B.toLiftBandTheory η Λ lam),
    B.exactAt W n η Λ lam (center n η Λ lam h)
  estimate : ∀ {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    (h : AdmissibleBandProfile B.toLiftBandTheory η Λ lam)
    (F : LocalLiftFamily M p W n η Λ),
    M.Separated η Λ →
    (∀ (l : Λ) (j : Fin n) (E : M.Index → ZMod (p ^ n)),
      M.admissible (p := p) (n := n) E →
      F.coordinate l j E = reference η l n (j.val + 1) E) →
    LiftComparisonBound B F lam (center n η Λ lam h)

-- Project 11 · P.M62188 · lines 75–94
open Classical in
/-- The towers share data D. Matching each coordinate with the tower at its
scale on admissible inputs suffices for the auxiliary comparison. -/
private theorem comparison_of_towers {T : LiftTowerTheory M p}
    {B : LiftComparisonTheory M p} {W : LiftSpace} {D : T.Data W}
    {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    (S : DenseLiftComparison T B D)
    (h : ∀ l ∈ Λ, LocalLiftParameters p η l)
    (hd : M.Separated η Λ)
    (L : ∀ l : Λ, T.Tower D η l)
    (F : LocalLiftFamily M p W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) (E : M.Index → ZMod (p ^ n)),
      M.admissible (p := p) (n := n) E →
      F.coordinate l j E = T.up (L l) (j.val + 1) n E) :
    LocalComparison B F := by
  intro hne hI lam hl
  have ok : AdmissibleBandProfile B.toLiftBandTheory η Λ lam :=
    admissibleBandProfile h hne hI hl
  refine ⟨S.center n η Λ lam ok, S.calibration n η Λ lam ok hd,
    S.exactness n η Λ lam ok, ?_⟩
  apply S.estimate ok F hd
  intro l j E hE
  rw [e l j E hE]
  exact (S.link (h l l.property) (hI l l.property) (L l) j E hE).symm

/-! ## Isometric transport -/

/-- An auxiliary space with an isometric realization that preserves
regularity, calibration, and exactness. -/
structure LiftCore (T : LiftTowerTheory M p) (B : LiftComparisonTheory M p)
    (W : LiftSpace) where
  auxiliary : LiftSpace
  realize : auxiliary.Point → W.Point
  isometry : Isometry realize
  transport : ∀ {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    (F : LocalLiftFamily M p auxiliary n η Λ),
    T.regular F →
    ∃ F' : LocalLiftFamily M p W n η Λ,
      T.regular F' ∧
      ∀ {σ : Type} [Fintype σ] (E : σ → M.Index → ZMod (p ^ n))
        (a : σ × (↥Λ × Fin n) → ℝ≥0),
        F'.comb E a = realize (F.comb E a)
  transport_calibration : ∀ {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {lam : ℝ≥0} {ζ : auxiliary.Point},
    B.calibrated auxiliary n η Λ lam ζ →
    B.calibrated W n η Λ lam (realize ζ)
  transport_exactness : ∀ {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {lam : ℝ≥0} {ζ : auxiliary.Point},
    B.exactAt auxiliary n η Λ lam ζ →
    B.exactAt W n η Λ lam (realize ζ)

-- Project 11 · P.M62188 · lines 96–104
/-- An isometric realization preserves the squared-distance estimate
and the two conditions on the comparison center. -/
theorem LocalComparison.transport {T : LiftTowerTheory M p}
    {B : LiftComparisonTheory M p} {W : LiftSpace}
    {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    (c : LiftCore T B W)
    {F : LocalLiftFamily M p c.auxiliary n η Λ}
    (h : LocalComparison B F)
    {F' : LocalLiftFamily M p W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → M.Index → ZMod (p ^ n))
      (a : σ × (↥Λ × Fin n) → ℝ≥0),
      F'.comb E a = c.realize (F.comb E a)) :
    LocalComparison B F' := by
  intro hne hI lam hl
  obtain ⟨ζ, hζ, hex, hbound⟩ := h hne hI lam hl
  refine ⟨c.realize ζ, c.transport_calibration hζ,
    c.transport_exactness hex, ?_⟩
  intro E a hE
  rw [e (fun _ : Unit => E) a, c.isometry.dist_eq]
  exact hbound E a hE

/-! ## Construction and assembly -/

/-- The local construction results used to assemble a family.

The tower is chosen before its finite truncation. The assembly theorem
takes all finite lifts together and preserves their individual coordinates.
The auxiliary space and its reference construction are shared by all scales. -/
structure LiftConstruction (T : LiftTowerTheory M p)
    (B : LiftComparisonTheory M p) where
  core : ∀ W : LiftSpace, Nonempty (LiftCore T B W)
  data : ∀ {W : LiftSpace} (c : LiftCore T B W), Nonempty (T.Data c.auxiliary)
  comparison : ∀ {W : LiftSpace} (c : LiftCore T B W)
    (D : T.Data c.auxiliary), 7 ≤ p → Nonempty (DenseLiftComparison T B D)
  tower : ∀ {W : LiftSpace} (c : LiftCore T B W)
    (D : T.Data c.auxiliary) {η l : ℝ},
    LocalLiftParameters p η l → Nonempty (T.Tower D η l)
  truncate : ∀ {W : LiftSpace} (c : LiftCore T B W)
    {D : T.Data c.auxiliary} {η l : ℝ},
    LocalLiftParameters p η l →
    ∀ (L : T.Tower D η l) (n : ℕ),
      ∃ F : ConstructedLift T D n η l, ∀ j, F.G j = T.up L j n
  assemble : ∀ {W : LiftSpace} (c : LiftCore T B W)
    {D : T.Data c.auxiliary} {n : ℕ} {η : ℝ} {Λ : Finset ℝ},
    (∀ l ∈ Λ, LocalLiftParameters p η l) →
    M.Separated η Λ →
    ∀ F : ∀ l : Λ, ConstructedLift T D n η l,
      7 ≤ p → 0 < η ∧ η < 1 / 4 →
      ∃ 𝒥 : LocalLiftFamily M p c.auxiliary n η Λ,
        T.regular 𝒥 ∧
        ∀ (l : Λ) (j : Fin n) (E : M.Index → ZMod (p ^ n)),
          M.admissible (p := p) (n := n) E →
          𝒥.coordinate l j E = (F l).G (j.val + 1) E

-- Project 11 · P.M62188 · lines 106–121
open Classical in
/-- Construct a regular local family with a comparison certificate and
a compatible lift tower at each scale.

The proof uses one auxiliary space, but the conclusion supplies a lift
separately at each scale. On admissible inputs coordinate `j` agrees
with level `j + 1` of this lift. -/
theorem exists_compatible_lift_family {T : LiftTowerTheory M p}
    {B : LiftComparisonTheory M p}
    (build : LiftConstruction T B)
    (W : LiftSpace) (n : ℕ) (η : ℝ) (Λ : Finset ℝ)
    (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℝ))
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → M.hi η l ≤ M.lo η l')
    (hp : 7 ≤ p) :
    ∃ 𝒥 : LocalLiftFamily M p W n η Λ,
      (T.regular 𝒥 ∧ LocalComparison B 𝒥) ∧
      ∀ l : Λ, ∃ S : RealizedLift T W n l η,
        TowerCompatible S ∧
        ∀ (j : Fin n) (E : M.Index → ZMod (p ^ n)),
          M.admissible (p := p) (n := n) E →
          𝒥.comb (fun _ : Unit => E)
            (fun q => if q.2 = (l, j) then 1 else 0) =
            S.realize (S.lift.G (j.val + 1) E) := by
  obtain ⟨c⟩ := build.core W
  obtain ⟨D⟩ := build.data c
  obtain ⟨S⟩ := build.comparison c D hp
  have h : ∀ l ∈ Λ, LocalLiftParameters p η l := by
    intro l hΛ
    exact ⟨hp, h0, h4, (hl l hΛ).1, (hl l hΛ).2⟩
  let L : ∀ l : Λ, T.Tower D η l :=
    fun l => Classical.choice (build.tower c D (h l l.property))
  let F : ∀ l : Λ, ConstructedLift T D n η l :=
    fun l => Classical.choose (build.truncate c (h l l.property) (L l) n)
  have hF : ∀ (l : Λ) (j : ℕ), (F l).G j = T.up (L l) j n := by
    intro l
    exact Classical.choose_spec (build.truncate c (h l l.property) (L l) n)
  obtain ⟨𝒥, hreg, e⟩ := build.assemble c h hd F hp ⟨h0, h4⟩
  obtain ⟨𝒥', hreg', e'⟩ := c.transport 𝒥 hreg
  have hcomp : LocalComparison B 𝒥 := by
    apply comparison_of_towers S h hd L 𝒥
    intro l j E hE
    rw [e l j E hE, hF l (j.val + 1)]
  refine ⟨𝒥', ⟨hreg', LocalComparison.transport c hcomp e'⟩, ?_⟩
  intro l
  let R : RealizedLift T W n l η :=
    { auxiliary := c.auxiliary
      realize := c.realize
      isometry := c.isometry
      lift := restrictConstructedLift (F l) (h l l.property) }
  refine ⟨R, ⟨D, L l, hF l⟩, ?_⟩
  intro j E hE
  change 𝒥'.coordinate l j E = c.realize ((F l).G (j.val + 1) E)
  unfold LocalLiftFamily.coordinate
  exact (e' (fun _ : Unit => E)
    (fun q => if q.2 = (l, j) then 1 else 0)).trans
      (congrArg c.realize (e l j E hE))

end RationalAbcReading.Lifts
