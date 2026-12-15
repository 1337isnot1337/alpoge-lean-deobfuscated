import RationalAbc.Lifts.MetricCone
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Basic
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate extension, constant terms, and box averages

Project 11, P.M10175, lines 10–86.
Project 11, P.M71466, lines 1–24.

The conditional averaging identity expresses uniformity and independence
of a finite random variable relative to an observation. Coordinate
extension uses a fresh uniform variable. Translation by an observable
function preserves the conditional averaging identity.

The constant-term argument uses polynomial evaluation over the algebraic
closure of the residue field. The box estimate uses two approximation
bounds and a distance bound for the unnormalized sum.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

namespace BoxAverage

open MetricCone

variable {Ω A B C : Type*}

/-- A function is observable through `Z` if it is constant on each fiber
of `Z`. -/
def Observable (Z : Ω → B) (f : Ω → A) : Prop :=
  ∀ ω ω', Z ω = Z ω' → f ω = f ω'

/-- A uniform finite variable independent of the observation `Z`.

The first field gives the conditional averaging identity. The second
field gives the corresponding realization property on each fiber. -/
structure UniformOver [Fintype A] (μ : (Ω → ℝ) → ℝ)
    (E : Ω → A) (Z : Ω → B) : Prop where
  average : ∀ f : A → B → ℝ,
    μ (fun ω => f (E ω) (Z ω)) =
      μ (fun ω => (∑ a : A, f a (Z ω)) / (Fintype.card A : ℝ))
  realize : ∀ ω : Ω, ∀ a : A,
    ∃ ω' : Ω, E ω' = a ∧ Z ω' = Z ω

namespace UniformOver

variable {μ : (Ω → ℝ) → ℝ} {E : Ω → A} {Z : Ω → B}

/-- Transport a conditional uniform law along an equivalence. -/
theorem equiv [Fintype A] [Fintype C]
    (h : UniformOver μ E Z) (e : A ≃ C) :
    UniformOver μ (fun ω => e (E ω)) Z := by
  constructor
  · intro f
    have h₁ := h.average (fun a z => f (e a) z)
    have hcard : Fintype.card A = Fintype.card C :=
      Fintype.card_congr e
    rw [hcard] at h₁
    refine h₁.trans ?_
    apply congrArg μ
    funext ω
    rw [e.sum_comp (fun a => f a (Z ω))]
  · intro ω a
    obtain ⟨ω', hE, hZ⟩ := h.realize ω (e.symm a)
    exact ⟨ω', by simp [hE], hZ⟩

/-- Adjoin a fresh uniform variable independent of both `E` and `Z`. -/
theorem pair [Fintype A] [Fintype C]
    {F : Ω → C} (hE : UniformOver μ E Z)
    (hF : UniformOver μ F (fun ω => (E ω, Z ω))) :
    UniformOver μ (fun ω => (E ω, F ω)) Z := by
  constructor
  · intro f
    have h₁ := hF.average
      (fun b x => f (x.1, b) x.2)
    have h₂ := hE.average
      (fun a z => (∑ b : C, f (a, b) z) / (Fintype.card C : ℝ))
    refine h₁.trans (h₂.trans ?_)
    apply congrArg μ
    funext ω
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]; ring
  · intro ω x
    obtain ⟨ω₁, ha, hz⟩ := hE.realize ω x.1
    obtain ⟨ω₂, hb, hp⟩ := hF.realize ω₁ x.2
    have he : E ω₂ = E ω₁ := congrArg Prod.fst hp
    have ho : Z ω₂ = Z ω₁ := congrArg Prod.snd hp
    exact ⟨ω₂, Prod.ext (he.trans ha) hb, ho.trans hz⟩

/-- An observable translation preserves conditional uniformity. -/
theorem shift [Fintype A] [AddGroup A]
    (h : UniformOver μ E Z) (d : Ω → A)
    (hd : Observable Z d) :
    UniformOver μ (fun ω => E ω + d ω) Z := by
  classical
  let b : B → A := fun z =>
    if hz : ∃ ω, Z ω = z then d (Classical.choose hz) else 0
  have hb : ∀ ω, b (Z ω) = d ω := by
    intro ω
    have hz : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    simp only [b, dif_pos hz]
    exact hd _ _ (Classical.choose_spec hz)
  constructor
  · intro f
    have h₁ := h.average (fun a z => f (a + b z) z)
    simp only [hb] at h₁
    refine h₁.trans ?_
    apply congrArg μ
    funext ω
    have hs : (∑ a : A, f (a + d ω) (Z ω)) =
        ∑ a : A, f a (Z ω) := by
      refine Finset.sum_bij (fun a _ => a + d ω) ?_ ?_ ?_ ?_
      · intro a _
        exact Finset.mem_univ _
      · intro a _ a' _ he
        exact add_right_cancel he
      · intro a _
        exact ⟨a - d ω, Finset.mem_univ _, sub_add_cancel a (d ω)⟩
      · intro a _
        rfl
    exact congrArg (fun s : ℝ => s / (Fintype.card A : ℝ)) hs
  · intro ω a
    obtain ⟨ω', he, hz⟩ := h.realize ω (a - d ω)
    refine ⟨ω', ?_, hz⟩
    change E ω' + d ω' = a
    rw [he, hd _ _ hz, sub_add_cancel]

end UniformOver

-- Project 11 · P.M10175 · lines 18–22
/-- Append the final coordinate. The inverse uses `Fin.init` and the
value at `Fin.last`. -/
def appendEquiv (A : Type*) (n : ℕ) :
    ((Fin n → A) × A) ≃ (Fin (n + 1) → A) where
  toFun x := Fin.snoc (α := fun _ => A) x.1 x.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv x := by simp
  right_inv f := by simp

-- Project 11 · P.M10175 · lines 10–25
/-- Extend a uniform vector by one coordinate while preserving its
independence from the observation and all original coordinates. -/
theorem extend_coordinates {N n : ℕ} [NeZero N]
    {μ : (Ω → ℝ) → ℝ} {E : Ω → Fin n → ZMod N} {Z : Ω → B}
    (hE : UniformOver μ E Z)
    (fresh : ∃ F : Ω → ZMod N,
      UniformOver μ F (fun ω => (E ω, Z ω))) :
    ∃ E' : Ω → Fin (n + 1) → ZMod N,
      UniformOver μ E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF⟩ := fresh
  let e := appendEquiv (ZMod N) n
  refine ⟨fun ω => e (E ω, F ω), (hE.pair hF).equiv e, ?_⟩
  intro ω a
  simp [e, appendEquiv]

section ConstantTerms

variable {p : ℕ} [Fact p.Prime] [NeZero p]

-- Project 11 · P.M71466 · lines 10–11
-- Project 11 · P.M10175 · lines 41–43
/-- Distinct residues remain distinct in the algebraic closure. -/
theorem injective_algebraic_cast {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective (fun a => (c a : ZMod p))) :
    Function.Injective
      (fun a => (c a : AlgebraicClosure (ZMod p))) := by
  intro a b hab
  apply hc
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  simpa only [map_intCast] using hab

open Classical in
-- Project 11 · P.M71466 · lines 19–22
/-- A polynomial of degree less than the number of distinct evaluation
points has zero constant coefficient if all evaluations vanish. -/
theorem constant_coeff_eq_zero {K : Type*} [Field K] {k : ℕ}
    (c : Fin k → K) (hc : Function.Injective c)
    (f : Polynomial K) (hdeg : f.natDegree < k)
    (hon : ∀ a, f.eval (c a) = 0) :
    f.coeff 0 = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  have hsub : Finset.univ.image c ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hf).mpr (hon a))
  have hcard : k ≤ f.natDegree := by
    calc
      k = (Finset.univ.image c).card := by
        rw [Finset.card_image_of_injective _ hc,
          Finset.card_univ, Fintype.card_fin]
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  exact (Nat.not_le_of_lt hdeg hcard).elim

/-- A filtration described by linear tests at each scale and level. -/
structure TestedFiltration (K W R : Type*) [Field K]
    [AddCommGroup W] [Module K W] where
  test : ℝ≥0 → ℝ → R → W →ₗ[K] K

namespace TestedFiltration

variable {K W R : Type*} [Field K]
    [AddCommGroup W] [Module K W]

/-- The filtration level is the common kernel of its tests. -/
def level (F : TestedFiltration K W R) (α : ℝ≥0) (s : ℝ) :
    Set W :=
  {x | ∀ r, F.test α s r x = 0}

end TestedFiltration

/-- Polynomial representatives for the tests of the extracted
filtration. Their constant coefficients give the tests at scale `k * α`.
Their evaluations give the tests at the individual sample points. -/
structure ConstantTermData (K W R A Y : Type*)
    [Field K] [AddCommGroup W] [Module K W] (k : ℕ) where
  source : A → ℝ≥0 → ℝ → Set W
  extracted : A → (Fin k → Y) → TestedFiltration K W R
  polynomial : A → (Fin k → Y) → ℝ≥0 → ℝ → W → R → Polynomial K
  degree_lt : ∀ a y α s x r,
    (polynomial a y α s x r).natDegree < k
  constant : ∀ a y α s x r,
    (polynomial a y α s x r).coeff 0 =
      (extracted a y).test ((k : ℝ≥0) * α) s r x

-- Project 11 · P.M71466 · lines 8–22
/-- Extract the constant term on each observation fiber.

The projection selects the coordinate used by the filtration. Uniform
realization supplies a point in the same fiber with the prescribed
coordinate. Observable labels have the same values at both points.
Root counting gives the zero polynomial. Its constant coefficient is
the filtration test at the scaled parameter. -/
theorem constant_term_extraction
    {n k : ℕ} {W R Y : Type*}
    [AddCommGroup W] [Module (AlgebraicClosure (ZMod p)) W]
    {μ : (Ω → ℝ) → ℝ}
    (j : Fin (n + 1))
    (c : Fin k → ℤ)
    (E : Ω → Fin (n + 1) → ZMod (p ^ n))
    (Z : Ω → B) (y : Fin k → Ω → Y)
    (L : ConstantTermData (AlgebraicClosure (ZMod p))
      W R (ZMod (p ^ n)) Y k)
    (hc : Function.Injective (fun a => (c a : ZMod p)))
    (hE : UniformOver μ E Z)
    (hy : ∀ a, Observable Z (y a))
    (hon : ∀ ω α s x, x ∈ L.source (E ω j) α s →
      ∀ r a,
        (L.polynomial (E ω j) (fun b => y b ω) α s x r).eval
          (c a : AlgebraicClosure (ZMod p)) = 0)
    (α : ℝ≥0) (s : ℝ) :
    ∀ ω a, L.source a α s ⊆
      (L.extracted a (fun b => y b ω)).level ((k : ℝ≥0) * α) s := by
  have hc' := injective_algebraic_cast (p := p) c hc
  intro ω a x hx r
  obtain ⟨ω', hproj, hZ⟩ := hE.realize ω (fun _ => a)
  have hj : E ω' j = a := congrFun hproj j
  have hlabels : (fun b => y b ω') = (fun b => y b ω) := by
    funext b
    exact hy b _ _ hZ
  have hx' : x ∈ L.source (E ω' j) α s := by
    rw [hj]
    exact hx
  have hsamples := hon ω' α s x hx' r
  rw [hj, hlabels] at hsamples
  rw [← L.constant a (fun b => y b ω) α s x r]
  exact constant_coeff_eq_zero
    (fun b => (c b : AlgebraicClosure (ZMod p))) hc'
    (L.polynomial a (fun b => y b ω) α s x r)
    (L.degree_lt _ _ _ _ _ _) hsamples

end ConstantTerms

section Coordinates

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Restrict an integer-valued configuration to a finite set of names. -/
def observation (I : Finset ι) (ω : ι → ℤ) :
    {x // x ∈ I} → ℤ :=
  fun x => ω x.1

/-- A box reads two named coordinates. Its scalar label depends only
on the sample parameter and those coordinates. -/
structure Box (ι : Type*) where
  left : ι
  right : ι
  scalar : ℤ → ℤ → ℤ → ℝ≥0

namespace Box

/-- The two coordinates read by the box. -/
def I (b : Box ι) : Finset ι :=
  {b.left, b.right}

/-- Evaluate the scalar label of the box. -/
def g (b : Box ι) (a : ℤ) (ω : ι → ℤ) : ℝ≥0 :=
  b.scalar a (ω b.left) (ω b.right)

/-- A box label is observable on every finite set that contains the
two coordinates of the box. -/
theorem observable_scalar (b : Box ι) (a : ℤ) {I : Finset ι}
    (hsub : b.I ⊆ I) :
    Observable (observation I) (b.g a) := by
  intro ω ω' e
  have hl : b.left ∈ I := hsub (by simp [Box.I])
  have hr : b.right ∈ I := hsub (by simp [Box.I])
  have el : ω b.left = ω' b.left :=
    congrFun e ⟨b.left, hl⟩
  have er : ω b.right = ω' b.right :=
    congrFun e ⟨b.right, hr⟩
  simp only [g, el, er]

end Box

/-- A chain of consecutive boxes with a name for each endpoint. -/
structure Chain (ι : Type*) (n : ℕ) where
  name : Fin (n + 1) → ι
  box : Fin n → Box ι
  endpoints : ∀ i,
    (box i).left = name i.castSucc ∧
    (box i).right = name i.succ

namespace Chain

/-- Read a named coordinate of a configuration. -/
def X (c : Chain ι n) (a : Fin (n + 1)) (ω : ι → ℤ) : ℤ :=
  ω (c.name a)

-- Project 11 · P.M10175 · lines 31–38
/-- The names of both endpoints belong to the observation set. -/
theorem box_subset (c : Chain ι n) (i : Fin n)
    {I : Finset ι} (hI : ∀ a, c.name a ∈ I) :
    (c.box i).I ⊆ I := by
  intro x hx
  simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [(c.endpoints i).1]
    exact hI i.castSucc
  · rw [(c.endpoints i).2]
    exact hI i.succ

-- Project 11 · P.M10175 · lines 39–40
/-- Scalar multiplication of an observable label by a box scalar
preserves observability. -/
theorem observable_label {Y : Type*} [SMul ℝ≥0 Y]
    (c : Chain ι n) (i : Fin n) (a : ℤ)
    {I : Finset ι} {u : (ι → ℤ) → Y}
    (hI : ∀ b, c.name b ∈ I)
    (hu : Observable (observation I) u) :
    Observable (observation I)
      (fun ω => (c.box i).g a ω • u ω) := by
  have hsub := c.box_subset i hI
  have hg := (c.box i).observable_scalar a hsub
  intro ω ω' e
  change (c.box i).g a ω • u ω = (c.box i).g a ω' • u ω'
  exact congrArg₂ (fun (r : ℝ≥0) (v : Y) => r • v)
    (hg ω ω' e) (hu ω ω' e)

variable {p : ℕ} [NeZero p]

/-- Reduce the named coordinates modulo `p ^ n`. -/
def coordinateShift (p : ℕ) [NeZero p] (c : Chain ι n)
    (ω : ι → ℤ) (a : Fin (n + 1)) : ZMod (p ^ n) :=
  (c.X a ω : ZMod (p ^ n))

-- Project 11 · P.M10175 · lines 46–49
/-- The observation determines every coordinate of the modular shift. -/
theorem observable_shift (c : Chain ι n) {I : Finset ι}
    (hI : ∀ a, c.name a ∈ I) :
    Observable (observation I) (coordinateShift p c) := by
  intro ω ω' e
  funext a
  have h : ω (c.name a) = ω' (c.name a) :=
    congrFun e ⟨c.name a, hI a⟩
  simp only [coordinateShift, X, h]

end Chain

end Coordinates

section Estimate

variable {ι X Y : Type*} [DecidableEq ι]
    [MetricSpace X] [MetricCone X] [HadamardSpace X]
    [SMul ℝ≥0 Y]
    {p n k : ℕ} [Fact p.Prime] [NeZero p]

/-- The operations used by a box average.

The slice at parameter zero deletes the final coordinate. The sum
operation acts on the cone. Its local counterpart acts on labels before
they are placed in the cone. -/
structure AverageData (ι X Y : Type*) (p n k : ℕ) [NeZero p] where
  slice : (Fin (n + 1) → ZMod (p ^ n)) → Fin n → ℤ →
    Fin n → ZMod (p ^ n)
  slice_zero : ∀ F i a, slice F i 0 a = F a.castSucc
  lift : ((ι → ℤ) → Fin n → ZMod (p ^ n)) → X
  place : ((ι → ℤ) → Y) → X
  total : (Fin k → ℤ) → (Fin k → X) → ℤ → X
  localTotal : (Fin k → ℤ) → (Fin k → Y) → ℤ → Y

namespace AverageData

/-- Apply the slice to a vector-valued random variable. -/
def sliced (L : AverageData ι X Y p n k)
    (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n))
    (i : Fin n) (a : ℤ) :
    (ι → ℤ) → Fin n → ZMod (p ^ n) :=
  fun ω => L.slice (F ω) i a

/-- A lifted sample with its box label. -/
def sample (L : AverageData ι X Y p n k)
    (i : Fin n) (d : Fin k → ℤ)
    (y : Fin k → (ι → ℤ) → Y)
    (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n))
    (a : Fin k) : X :=
  L.lift (L.sliced F i (d a)) ⊞₂ L.place (y a)

/-- The normalized sum at the constant parameter. -/
def average (L : AverageData ι X Y p n k)
    (i : Fin n) (d : Fin k → ℤ)
    (y : Fin k → (ι → ℤ) → Y)
    (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n)) : X :=
  (k : ℝ≥0)⁻¹ • L.total d (L.sample i d y F) 0

/-- The normalized local label at the constant parameter. -/
def labelAverage (L : AverageData ι X Y p n k)
    (d : Fin k → ℤ) (y : Fin k → (ι → ℤ) → Y)
    (ω : ι → ℤ) : Y :=
  (k : ℝ≥0)⁻¹ • L.localTotal d (fun a => y a ω) 0

/-- The zero-slice lift with the normalized local label. -/
def center (L : AverageData ι X Y p n k)
    (d : Fin k → ℤ) (y : Fin k → (ι → ℤ) → Y)
    (E : (ι → ℤ) → Fin n → ZMod (p ^ n)) : X :=
  L.lift E ⊞₂ L.place (L.labelAverage d y)

-- Project 11 · P.M10175 · line 44
/-- The normalized local sum is observable when each label is
observable. -/
theorem observable_label_average (L : AverageData ι X Y p n k)
    (d : Fin k → ℤ) (y : Fin k → (ι → ℤ) → Y)
    {I : Finset ι}
    (hy : ∀ a, Observable (observation I) (y a)) :
    Observable (observation I) (L.labelAverage d y) := by
  intro ω ω' e
  have he : (fun a => y a ω) = (fun a => y a ω') := by
    funext a
    exact hy a ω ω' e
  unfold labelAverage
  rw [he]

end AverageData

/-- The coordinatewise shift of an extended vector. -/
def shiftedExtension (c : Chain ι n)
    (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n))
    (ω : ι → ℤ) (a : Fin (n + 1)) : ZMod (p ^ n) :=
  F ω a + Chain.coordinateShift p c ω a

/-- The coordinatewise shift of the original vector. -/
def shiftedVector (c : Chain ι n)
    (E : (ι → ℤ) → Fin n → ZMod (p ^ n))
    (ω : ι → ℤ) (a : Fin n) : ZMod (p ^ n) :=
  E ω a + Chain.coordinateShift p c ω a.castSucc

/-- The labels attached to the sample parameters of one box. -/
def boxLabels (c : Chain ι n) (i : Fin n)
    (d : Fin k → ℤ) (u : (ι → ℤ) → Y)
    (a : Fin k) (ω : ι → ℤ) : Y :=
  (c.box i).g (d a) ω • u ω

-- Project 11 · P.M10175 · lines 29–84
/-- Bound the distance between the shifted and original box centers.

The approximation estimate applies to every uniform extended vector.
The individual sample estimate controls the cost of a coordinate shift.
The sum estimate controls the distance between unnormalized sums.

The proof constructs the observable labels and modular shift from the
endpoint names. It then extends the vector, translates it, and applies
the approximation estimate to both uniform laws. -/
theorem box_average_estimate
    (L : AverageData ι X Y p n k)
    (μ : ((ι → ℤ) → ℝ) → ℝ)
    (c : Chain ι n) (I : Finset ι)
    (u : (ι → ℤ) → Y) (i : Fin n)
    (d : Fin k → ℤ) (t δ : ℝ)
    (ht₀ : 4 ≤ t) (hk : 0 < k)
    (hI : ∀ a, c.name a ∈ I)
    (hu : Observable (observation I) u)
    (hinj : Function.Injective (fun a => (d a : ZMod p)))
    (fresh : ∀ E : (ι → ℤ) → Fin n → ZMod (p ^ n),
      UniformOver μ E (observation I) →
      ∃ F : (ι → ℤ) → ZMod (p ^ n),
        UniformOver μ F (fun ω => (E ω, observation I ω)))
    (approximation :
      ∀ (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n))
        (y : Fin k → (ι → ℤ) → Y),
        0 < t →
        Function.Injective (fun a => (d a : ZMod p)) →
        UniformOver μ F (observation I) →
        (∀ a, Observable (observation I) (y a)) →
        dist (L.average i d y F)
          (L.center d y (L.sliced F i 0)) ≤ 2 / t)
    (sample_bound :
      ∀ (F : (ι → ℤ) → Fin (n + 1) → ZMod (p ^ n)),
        UniformOver μ F (observation I) →
        ∀ a : Fin k,
          dist
            (L.sample i d (boxLabels c i d u)
              (shiftedExtension c F) a)
            (L.sample i d (boxLabels c i d u) F a) ≤ δ + 1 / 2)
    (sum_bound :
      Function.Injective
        (fun a => (d a : AlgebraicClosure (ZMod p))) →
      ∀ f g : Fin k → X,
        dist (L.total d f 0) (L.total d g 0) ≤
          ∑ a : Fin k, dist (f a) (g a))
    (scale_dist : ∀ (r : ℝ≥0) (x y : X),
      dist (r • x) (r • y) = (r : ℝ) * dist x y) :
    Observable (observation I)
        (L.labelAverage d (boxLabels c i d u)) ∧
      ∀ E : (ι → ℤ) → Fin n → ZMod (p ^ n),
        UniformOver μ E (observation I) →
        dist
          (L.center d (boxLabels c i d u) (shiftedVector c E))
          (L.center d (boxLabels c i d u) E) ≤ δ + 2 := by
  -- Project 11 · P.M10175 · lines 31–40
  let y := boxLabels c i d u
  have label : ∀ a, Observable (observation I) (y a) := by
    intro a
    exact c.observable_label i (d a) hI hu
  -- Project 11 · P.M10175 · lines 41–44
  have hinj' := injective_algebraic_cast (p := p) d hinj
  refine ⟨L.observable_label_average d y label, ?_⟩
  intro E hE
  -- Project 11 · P.M10175 · lines 45–51
  obtain ⟨E', hE', hext⟩ :=
    extend_coordinates hE (fresh E hE)
  have hf : Observable (observation I)
      (Chain.coordinateShift p c) :=
    c.observable_shift hI
  let F := shiftedExtension c E'
  have hF : UniformOver μ F (observation I) := by
    exact hE'.shift (Chain.coordinateShift p c) hf
  -- Project 11 · P.M10175 · lines 52–58
  have s₀ : L.sliced E' i 0 = E := by
    funext ω a
    change L.slice (E' ω) i 0 a = E ω a
    rw [L.slice_zero, hext]
  have s₁ : L.sliced F i 0 = shiftedVector c E := by
    funext ω a
    change L.slice (F ω) i 0 a =
      E ω a + Chain.coordinateShift p c ω a.castSucc
    rw [L.slice_zero]
    change E' ω a.castSucc + Chain.coordinateShift p c ω a.castSucc =
      E ω a + Chain.coordinateShift p c ω a.castSucc
    rw [hext]
  -- Project 11 · P.M10175 · lines 59–65
  have ht : 0 < t := by linarith
  have hfirst := approximation E' y ht hinj hE' label
  have hsecond := approximation F y ht hinj hF label
  rw [s₀] at hfirst
  rw [s₁] at hsecond
  -- Project 11 · P.M10175 · lines 66–71
  have htotal := sum_bound hinj'
    (L.sample i d y F) (L.sample i d y E')
  have hsum :
      (∑ a : Fin k,
        dist (L.sample i d y F a) (L.sample i d y E' a)) ≤
          (k : ℝ) * (δ + 1 / 2) := by
    have h := Finset.sum_le_card_nsmul
      (Finset.univ : Finset (Fin k))
      (fun a => dist (L.sample i d y F a) (L.sample i d y E' a))
      (δ + 1 / 2)
      (fun a _ => sample_bound E' hE' a)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  -- Project 11 · P.M10175 · lines 72–78
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmid :
      dist (L.average i d y F) (L.average i d y E') ≤ δ + 1 / 2 := by
    unfold AverageData.average
    rw [scale_dist, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact htotal.trans hsum
  -- Project 11 · P.M10175 · lines 79–84
  have herror : 2 / t ≤ 1 / 2 := by
    have hhalf : (2 : ℝ) / 4 = 1 / 2 := by
      apply (div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).2
      ring
    rw [← hhalf, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  change dist (L.center d y (shiftedVector c E)) (L.center d y E) ≤
    δ + 2
  calc
    dist (L.center d y (shiftedVector c E)) (L.center d y E)
        ≤ dist (L.center d y (shiftedVector c E)) (L.average i d y F) +
            dist (L.average i d y F) (L.average i d y E') +
            dist (L.average i d y E') (L.center d y E) :=
      dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := by
      exact add_le_add
        (add_le_add (by rw [dist_comm]; exact hsecond) hmid) hfirst
    _ ≤ δ + 2 := by linarith

end Estimate

end BoxAverage

end RationalAbcReading.Lifts
