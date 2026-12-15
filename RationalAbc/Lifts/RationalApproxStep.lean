import RationalAbc.Lifts.MetricCone
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rational approximation and diagonal assembly for the lift family

Reading edition of Alpöge–Anonymous–Claude, Project 11.

* `P.M01936`, lines 11–18 and 21–106.
* `P.M90697`, lines 16–34 and 38–56.

The probability, rationality, and equivariance interfaces below isolate the
upstream results used by the two modules as explicit hypotheses. The proofs
implement reduction of residues, composition of exceptional sets, the metric
error estimates, transport by a permutation, and induction on the triangular
array of levels.
-/

noncomputable section

namespace RationalAbcReading.Lifts.RationalApproxStep

/-! ## Exceptional sets and residue reduction -/

/-- A nonnegative, monotone, subadditive cost on exceptional sets. -/
structure EventCost (α : Type*) where
  cost : Set α → ℝ
  empty : cost ∅ = 0
  nonneg : ∀ S, 0 ≤ cost S
  mono : ∀ {S T}, S ⊆ T → cost S ≤ cost T
  union_le : ∀ S T, cost (S ∪ T) ≤ cost S + cost T

namespace EventCost

variable {α : Type*} (μ : EventCost α)

/-- A predicate holds outside an exceptional set of cost at most `ε`. -/
def Often (ε : ℝ) (P : α → Prop) : Prop :=
  ∃ S : Set α, μ.cost S ≤ ε ∧ ∀ a, a ∉ S → P a

theorem often_all {ε : ℝ} {P : α → Prop}
    (hε : 0 ≤ ε) (hP : ∀ a, P a) :
    μ.Often ε P := by
  refine ⟨∅, ?_, fun a _ => hP a⟩
  rw [μ.empty]
  exact hε

theorem often_mono {ε ε' : ℝ} {P Q : α → Prop}
    (h : μ.Often ε P) (hε : ε ≤ ε')
    (hPQ : ∀ a, P a → Q a) :
    μ.Often ε' Q := by
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨S, hS.trans hε, fun a ha => hPQ a (hP a ha)⟩

theorem often_and {ε δ : ℝ} {P Q : α → Prop}
    (hP : μ.Often ε P) (hQ : μ.Often δ Q) :
    μ.Often (ε + δ) (fun a => P a ∧ Q a) := by
  obtain ⟨S, hS, hP⟩ := hP
  obtain ⟨T, hT, hQ⟩ := hQ
  refine ⟨S ∪ T, (μ.union_le S T).trans (add_le_add hS hT), ?_⟩
  intro a ha
  exact ⟨hP a (fun h => ha (Or.inl h)),
    hQ a (fun h => ha (Or.inr h))⟩

end EventCost

/-- Residue reduction from level `n` to level `j`. -/
def reduceResidue (p j : ℕ) {n : ℕ} (a : ZMod (p ^ n)) :
    ZMod (p ^ j) :=
  a.cast

/-- An integer-valued function reduced modulo `m`. -/
def integerResidue {Ω : Type*} (m : ℕ) (V : Ω → ℤ) :
    Ω → ZMod m :=
  fun ω => (V ω : ZMod m)

/-- The natural representative reconstructs its residue. -/
theorem residue_reconstruction {k : ℕ} [NeZero k] (a : ZMod k) :
    (a.val : ZMod k) = a :=
  ZMod.natCast_zmod_val a

-- Project 11 · P.M01936 · lines 12–17
/-- Reduction preserves the residue of every integer. -/
theorem reduce_integer_residue {p n j : ℕ} [NeZero p]
    (hj : j ≤ n) (a : ℤ) :
    reduceResidue p j (n := n) (a : ZMod (p ^ n)) =
      (a : ZMod (p ^ j)) := by
  unfold reduceResidue
  exact ZMod.cast_intCast (pow_dvd_pow p hj) a

/-- The regularity and exceptional-set conditions for an integer model. -/
def ResidueTest {Ω : Type*} (μ : EventCost Ω)
    (regular : ∀ m : ℕ, (Ω → ZMod m) → Prop)
    (J : ℝ) (m : ℕ) (E : Ω → ZMod m) (V : Ω → ℤ) : Prop :=
  regular m E ∧
    μ.cost {ω | E ω ≠ integerResidue m V ω} ≤ J⁻¹ ^ 4

-- Project 11 · P.M01936 · lines 12–17
/-- A residue test descends to every lower prime-power level.
The exceptional-set bound remains `J⁻¹ ^ 4`. -/
theorem residueTest_reduce {Ω : Type*}
    {μ : EventCost Ω}
    {regular : ∀ m : ℕ, (Ω → ZMod m) → Prop}
    {J : ℝ} {p n j : ℕ} [Fact p.Prime] [NeZero p]
    (hj : j ≤ n)
    (hregular : ∀ E : Ω → ZMod (p ^ n),
      regular (p ^ n) E →
        regular (p ^ j) (reduceResidue p j ∘ E))
    {E : Ω → ZMod (p ^ n)} {V : Ω → ℤ}
    (h : ResidueTest μ regular J (p ^ n) E V) :
    ResidueTest μ regular J (p ^ j)
      (reduceResidue p j ∘ E) V := by
  refine ⟨hregular E h.1, (μ.mono ?_).trans h.2⟩
  intro ω hω
  change (reduceResidue p j ∘ E) ω ≠
    integerResidue (p ^ j) V ω at hω
  change E ω ≠ integerResidue (p ^ n) V ω
  intro heq
  apply hω
  simp only [Function.comp_apply, integerResidue] at heq ⊢
  rw [heq]
  exact reduce_integer_residue hj (V ω)

/-! ## Rational parameters and metric errors -/

/-- Rationality with a radius bound and a height bound. -/
structure Rationality (U : Type*) where
  IsRat : U → ℝ → ℝ → Prop
  mono : ∀ {u R B R' B'}, IsRat u R B →
    R ≤ R' → B ≤ B' → IsRat u R' B'

-- Project 11 · P.M01936 · lines 33–38
/-- The scale inequalities used by the two approximation operations. -/
theorem scale_bounds {lam J t R : ℝ}
    (hlam : 2 ≤ lam)
    (hJ : lam ^ 138 ≤ J)
    (hR : R ≤ lam)
    (ht : t ^ 2 ≤ lam) :
    J ≤ J ^ 2 ∧
    R + lam * t ^ 2 + 2 ≤ lam ^ 3 ∧
    lam ^ 17 + lam ^ 137 ≤ lam ^ 138 := by
  have hlam₀ : 0 ≤ lam := by nlinarith
  have hlam₁ : 1 ≤ lam := by nlinarith
  have hJ₁ : 1 ≤ J :=
    (one_le_pow₀ (n := 138) hlam₁).trans hJ
  have h17 : lam ^ 17 ≤ lam ^ 137 :=
    pow_le_pow_right₀ hlam₁ (by norm_num)
  have h137 : 0 ≤ lam ^ 137 := by positivity
  have h138 : lam ^ 138 = lam ^ 137 * lam := by
    rw [show 138 = 137 + 1 from rfl, pow_succ]
  have hprod : lam * t ^ 2 ≤ lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht hlam₀]
  have hcubic : lam ^ 2 + lam + 2 ≤ lam ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlam)
      (show 0 ≤ lam ^ 2 + lam + 1 by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hJ₁)
      (show 0 ≤ J by nlinarith)]
  · nlinarith
  · rw [h138]
    nlinarith [mul_nonneg h137 (sub_nonneg.mpr hlam)]

-- Project 11 · P.M01936 · lines 60–64 and 86–87
/-- The two height increments fit into the final height budget. -/
theorem rational_height_budget {lam B : ℝ} (hlam : 2 ≤ lam) :
    B + lam ^ (3 * 2 + 11) + lam ^ (30 * 3 + 47) ≤
      B + lam ^ 138 := by
  have h₁ : 1 ≤ lam := by nlinarith
  have h₀ : 0 ≤ lam := by nlinarith
  have h17 : lam ^ 17 ≤ lam ^ 137 :=
    pow_le_pow_right₀ h₁ (by norm_num)
  have h137 : 0 ≤ lam ^ 137 := by positivity
  have h138 : lam ^ 138 = lam ^ 137 * lam := by
    rw [show 138 = 137 + 1 from rfl, pow_succ]
  change B + lam ^ 17 + lam ^ 137 ≤ B + lam ^ 138
  rw [h138]
  nlinarith [mul_nonneg h137 (sub_nonneg.mpr hlam)]

-- Project 11 · P.M01936 · lines 65–85
/-- Compose the first approximation, the common translation, the
correction, and the comparison with the lower-level target. -/
theorem rational_metric_error {X : Type*} [MetricSpace X]
    {a b a' b' first corrected target : X} {e δ : ℝ}
    (hbase : dist a b ≤ e)
    (htranslate : dist a' b' ≤ dist a b)
    (hfirst : dist first a' ≤ 1)
    (hcorrect : dist corrected b' ≤ dist first b' + 1)
    (htarget : dist b' target ≤ δ + 2) :
    dist corrected target ≤ e + δ + 4 := by
  have h₁ := dist_triangle first a' b'
  have h₂ := dist_triangle corrected b' target
  nlinarith

-- Project 11 · P.M01936 · lines 65–66
/-- Both approximation operations consume one exceptional-set increment. -/
theorem rational_exception_budget {σ τ₁ τ₃ : ℝ}
    (hτ : τ₃ ≤ τ₁) :
    σ + τ₁ + τ₃ ≤ σ + 2 * τ₁ := by
  nlinarith

/-! ## The concrete approximation step -/

/-- Data shared by the residue tests and the rational approximations.

The index type `ι` represents the selected primes. The type `Ω` is the
sample space. The type `U` contains the global rational points. The type
`X` contains their local metric realizations. -/
structure ApproximationData (ι Ω U X : Type*) [MetricSpace X] where
  samples : EventCost Ω
  primes : EventCost ι
  prime : ι → ℕ
  prime_isPrime : ∀ i, (prime i).Prime
  regular : ∀ m : ℕ, (Ω → ZMod m) → Prop
  regular_reduce : ∀ (i : ι) {n j : ℕ}, j ≤ n →
    ∀ E : Ω → ZMod (prime i ^ n),
      regular (prime i ^ n) E →
      regular (prime i ^ j) (reduceResidue (prime i) j ∘ E)
  rational : Rationality U
  realize : ι → U → X
  target : ∀ (i : ι) (j : ℕ), (Ω → ZMod (prime i ^ j)) → X
  admissible : (Ω → ℤ) → Prop
  independent : (Ω → ℤ) → Prop
  J : ℝ

namespace ApproximationData

variable {ι Ω U X : Type*} [MetricSpace X]
variable (D : ApproximationData ι Ω U X)

/-- A valid residue test at one prime and one level. -/
def Test (i : ι) (n : ℕ)
    (E : Ω → ZMod (D.prime i ^ n)) (V : Ω → ℤ) : Prop :=
  ResidueTest D.samples D.regular D.J (D.prime i ^ n) E V

/-- Evaluate the level-`j` target on a level-`n` test. -/
def upperTarget (i : ι) (n j : ℕ)
    (E : Ω → ZMod (D.prime i ^ n)) : X :=
  D.target i j (reduceResidue (D.prime i) j ∘ E)

/-- The local lift condition at a single prime. -/
def LocalLift (n j : ℕ) (error : ℝ)
    (u : U) (V : Ω → ℤ) (i : ι) : Prop :=
  ∀ E : Ω → ZMod (D.prime i ^ n), D.Test i n E V →
    dist (D.realize i u) (D.upperTarget i n j E) ≤ error

/-- The lift condition with separate exceptional-set and metric budgets. -/
def Lift (n j : ℕ) (loss error : ℝ)
    (u : U) (V : Ω → ℤ) : Prop :=
  D.primes.Often loss (D.LocalLift n j error u V)

/-- Uniform size control on an integer-valued model. -/
def Bounded (V : Ω → ℤ) (M : ℝ) : Prop :=
  ∀ ω, |(V ω : ℝ)| ≤ M

-- Project 11 · P.M01936 · lines 12–17 and 67–70
theorem test_reduce {n j : ℕ} (hj : j ≤ n)
    (i : ι) {E : Ω → ZMod (D.prime i ^ n)} {V : Ω → ℤ}
    (hE : D.Test i n E V) :
    D.Test i j (reduceResidue (D.prime i) j ∘ E) V := by
  letI : Fact (D.prime i).Prime := ⟨D.prime_isPrime i⟩
  letI : NeZero (D.prime i) := ⟨(D.prime_isPrime i).ne_zero⟩
  exact residueTest_reduce hj (D.regular_reduce i hj) hE

theorem lift_mono {n j : ℕ} {σ σ' e e' : ℝ}
    {u : U} {V : Ω → ℤ}
    (h : D.Lift n j σ e u V)
    (hσ : σ ≤ σ') (he : e ≤ e') :
    D.Lift n j σ' e' u V := by
  apply D.primes.often_mono h hσ
  intro i hi E hE
  exact (hi E hE).trans he

/-- The local data for the common translation and the correction.
The common translation is nonexpansive. -/
structure Translation (V : Ω → ℤ) (u : U) (base : ι → X) where
  shifted : ι → X → X
  nonexpansive : ∀ i x y,
    dist (shifted i x) (shifted i y) ≤ dist x y

/-- Transport by a permutation of the sample space. The inverse action
preserves rational bounds and the relevant local distances. -/
structure Transport (n j : ℕ) where
  undo : Equiv.Perm Ω → U → U
  rational_undo : ∀ (g : Equiv.Perm Ω) {u R B},
    D.rational.IsRat u R B →
      D.rational.IsRat (undo g u) R B
  test_comp : ∀ (g : Equiv.Perm Ω) (i : ι)
    (E : Ω → ZMod (D.prime i ^ n)) (V : Ω → ℤ),
    D.Test i n E V → D.Test i n (E ∘ g.symm) (V ∘ g.symm)
  distance_undo : ∀ (g : Equiv.Perm Ω) (i : ι) (u : U)
    (E : Ω → ZMod (D.prime i ^ n)),
    dist (D.realize i (undo g u)) (D.upperTarget i n j E) =
      dist (D.realize i u) (D.upperTarget i n j (E ∘ g.symm))

-- Project 11 · P.M01936 · lines 46–51 and 86–89
/-- Return an approximation for a permuted model to the original model. -/
theorem transport_lift {n j : ℕ} (T : D.Transport n j)
    (g : Equiv.Perm Ω) {V : Ω → ℤ} {u : U} {σ e R B : ℝ}
    (hu : D.rational.IsRat u R B)
    (hl : D.Lift n j σ e u (V ∘ g.symm)) :
    D.rational.IsRat (T.undo g u) R B ∧
      D.Lift n j σ e (T.undo g u) V := by
  refine ⟨T.rational_undo g hu, ?_⟩
  apply D.primes.often_mono hl le_rfl
  intro i hi E hE
  rw [T.distance_undo g i u E]
  exact hi (E ∘ g.symm) (T.test_comp g i E V hE)

/-- The two upstream rational approximation operations.

The first operation constructs a rational approximation to the translated
point. The second operation corrects it relative to the translated base.
The comparison hypothesis concerns only the local target at level `j`. -/
structure StepInputs (n j : ℕ) (u : U) (base : ι → X)
    (lam t R B M δ τ₁ τ₃ : ℝ) where
  transport : D.Transport n j
  rearrange : ∀ V : Ω → ℤ, D.admissible V →
    Nonempty ι →
    ∃ g : Equiv.Perm Ω,
      D.admissible (V ∘ g.symm) ∧ D.independent (V ∘ g.symm)
  translate : ∀ V : Ω → ℤ, D.admissible V → D.independent V →
    Translation V u base
  first : ∀ (V : Ω → ℤ) (hV : D.admissible V)
    (hind : D.independent V),
    D.rational.IsRat u R B →
    R + lam * t ^ 2 + 2 ≤ lam ^ 3 →
    ∃ a : U,
      D.rational.IsRat a (R + lam * t ^ 2 + 1)
        (B + lam ^ (3 * 2 + 11)) ∧
      D.primes.Often τ₁ (fun i =>
        dist (D.realize i a)
          ((translate V hV hind).shifted i (D.realize i u)) ≤ 1)
  correct : ∀ (V : Ω → ℤ) (hV : D.admissible V)
    (hind : D.independent V) (a : U),
    D.rational.IsRat a (R + lam * t ^ 2 + 1)
      (B + lam ^ (3 * 2 + 11)) →
    R + lam * t ^ 2 + 2 ≤ lam ^ 3 →
    ∃ b : U,
      D.rational.IsRat b (R + lam * t ^ 2 + 2)
        (B + lam ^ (3 * 2 + 11) + lam ^ (30 * 3 + 47)) ∧
      D.primes.Often τ₃ (fun i =>
        dist (D.realize i b)
          ((translate V hV hind).shifted i (base i)) ≤
        dist (D.realize i a)
          ((translate V hV hind).shifted i (base i)) + 1)
  compare : ∀ (V : Ω → ℤ) (hV : D.admissible V)
    (hind : D.independent V),
    Bounded V M →
    ∀ (i : ι) (E : Ω → ZMod (D.prime i ^ j)),
      D.Test i j E V →
      dist ((translate V hV hind).shifted i (base i))
        (D.target i j E) ≤ δ + 2

-- Project 11 · P.M01936 · lines 39–89
/-- Construct the rational lift for every admissible bounded model.
The radius increment is `lam * t ^ 2 + 2`. The height increment is
`lam ^ 138`. The exceptional-set and metric increments are independent. -/
theorem rational_approximation
    {n j : ℕ} {u : U} {base : ι → X}
    {lam t R B M δ τ₁ τ₃ σ e : ℝ}
    (hj : j ≤ n)
    (hlam : 2 ≤ lam)
    (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₃ ≤ τ₁)
    (hR : R + lam * t ^ 2 + 2 ≤ lam ^ 3)
    (hu : D.rational.IsRat u R B)
    (hbase : D.primes.Often σ
      (fun i => dist (D.realize i u) (base i) ≤ e))
    (H : D.StepInputs n j u base lam t R B M δ τ₁ τ₃)
    (V : Ω → ℤ) (hV : D.admissible V) (hsize : Bounded V M) :
    ∃ b : U,
      D.rational.IsRat b (R + lam * t ^ 2 + 2) (B + lam ^ 138) ∧
      D.Lift n j (σ + 2 * τ₁) (e + δ + 4) b V := by
  have hlam₀ : 0 ≤ lam := by nlinarith
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · letI : IsEmpty ι := hempty
    refine ⟨u, D.rational.mono hu ?_ ?_, ?_⟩
    · nlinarith [mul_nonneg hlam₀ (sq_nonneg t)]
    · nlinarith [show 0 ≤ lam ^ 138 by positivity]
    · have hσ : σ ≤ σ + 2 * τ₁ := by nlinarith
      unfold Lift
      refine D.primes.often_mono hbase hσ ?_
      intro i
      exact isEmptyElim i
  · obtain ⟨g, hperm, hind⟩ := H.rearrange V hV hnonempty
    let V' : Ω → ℤ := V ∘ g.symm
    have hsize' : Bounded V' M := by
      intro ω
      exact hsize (g.symm ω)
    obtain ⟨a, ha, hfirst⟩ := H.first V' hperm hind hu hR
    obtain ⟨b, hb, hcorrect⟩ := H.correct V' hperm hind a ha hR
    have hb' : D.rational.IsRat b
        (R + lam * t ^ 2 + 2) (B + lam ^ 138) :=
      D.rational.mono hb le_rfl (rational_height_budget hlam)
    have hlift : D.Lift n j (σ + 2 * τ₁) (e + δ + 4) b V' := by
      have hboth := D.primes.often_and
        (D.primes.often_and hbase hfirst) hcorrect
      have hbudget : σ + τ₁ + τ₃ ≤ σ + 2 * τ₁ :=
        rational_exception_budget hτ
      unfold Lift
      refine D.primes.often_mono hboth hbudget ?_
      intro i hi E hE
      obtain ⟨⟨hbase_i, hfirst_i⟩, hcorrect_i⟩ := hi
      have htest := D.test_reduce hj i hE
      have hcompare := H.compare V' hperm hind hsize' i
        (reduceResidue (D.prime i) j ∘ E) htest
      have hshift := (H.translate V' hperm hind).nonexpansive i
        (D.realize i u) (base i)
      exact rational_metric_error hbase_i hshift hfirst_i
        hcorrect_i hcompare
    exact ⟨H.transport.undo g b,
      D.transport_lift H.transport g (V := V) hb' hlift⟩

-- Project 11 · P.M01936 · lines 91–96
/-- The standard integer representative satisfies the required size bound. -/
theorem representative_bound {m : ℕ} [NeZero m]
    (E : Ω → ZMod m) :
    Bounded (fun ω => ((E ω).val : ℤ)) (m : ℝ) := by
  intro ω
  have h : ((E ω).val : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (ZMod.val_lt (E ω)).le
  simpa only [Int.cast_natCast, abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) (E ω).val)] using h

-- Project 11 · P.M01936 · lines 97–105
/-- A representative test controls every conjugate regular test.
The extra comparison costs one exceptional-set increment and one metric
increment. -/
theorem uniform_target_bound
    {n j : ℕ} {σ τ e c : ℝ} {u : U} {V : Ω → ℤ}
    (hj : j ≤ n)
    (reference : ι → X)
    (E₀ : ∀ i, Ω → ZMod (D.prime i ^ n))
    (hE₀ : ∀ i, D.Test i n (E₀ i) V)
    (hlift : D.Lift n j σ e u V)
    (hcopy : D.primes.Often τ
      (fun i => dist (D.realize i u) (reference i) ≤ c))
    (hconj : ∀ (i : ι) (E F : Ω → ZMod (D.prime i ^ j)),
      D.regular (D.prime i ^ j) E →
      D.regular (D.prime i ^ j) F →
      dist (D.target i j E) (reference i) =
        dist (D.target i j F) (reference i)) :
    D.primes.Often (σ + τ) (fun i =>
      ∀ E : Ω → ZMod (D.prime i ^ j),
        D.regular (D.prime i ^ j) E →
        dist (D.target i j E) (reference i) ≤ e + c) := by
  apply D.primes.often_mono (D.primes.often_and hlift hcopy) le_rfl
  intro i hi E hE
  have htest := D.test_reduce hj i (hE₀ i)
  have h₁ := hi.1 (E₀ i) (hE₀ i)
  have h₂ := hi.2
  rw [hconj i E (reduceResidue (D.prime i) j ∘ E₀ i) hE htest.1]
  calc
    dist (D.target i j (reduceResidue (D.prime i) j ∘ E₀ i))
        (reference i) ≤
        dist (D.upperTarget i n j (E₀ i)) (D.realize i u) +
          dist (D.realize i u) (reference i) :=
      dist_triangle _ _ _
    _ ≤ e + c := by
      rw [dist_comm (D.upperTarget i n j (E₀ i)) (D.realize i u)]
      exact add_le_add h₁ h₂

-- Project 11 · P.M01936 · lines 21–106
/-- Assemble the rational approximation family and its uniform target
estimate using the standard residue representative. -/
theorem rational_approximation_step
    {n j m : ℕ} [NeZero m] {u : U} {base : ι → X}
    {lam t R B δ τ₁ τ₃ σ e c : ℝ}
    (hj : j ≤ n)
    (hlam : 2 ≤ lam)
    (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₃ ≤ τ₁)
    (hR : R + lam * t ^ 2 + 2 ≤ lam ^ 3)
    (hu : D.rational.IsRat u R B)
    (hbase : D.primes.Often σ
      (fun i => dist (D.realize i u) (base i) ≤ e))
    (H : D.StepInputs n j u base lam t R B (m : ℝ) δ τ₁ τ₃)
    (seed : Ω → ZMod m)
    (hseed : D.admissible (fun ω => ((seed ω).val : ℤ)))
    (htests : ∀ V, D.admissible V →
      ∀ i, ∃ E : Ω → ZMod (D.prime i ^ n), D.Test i n E V)
    (reference : ι → X)
    (hcopy : ∀ b,
      D.rational.IsRat b (R + lam * t ^ 2 + 2) (B + lam ^ 138) →
      D.primes.Often τ₃
        (fun i => dist (D.realize i b) (reference i) ≤ c))
    (hconj : ∀ (i : ι) (E F : Ω → ZMod (D.prime i ^ j)),
      D.regular (D.prime i ^ j) E →
      D.regular (D.prime i ^ j) F →
      dist (D.target i j E) (reference i) =
        dist (D.target i j F) (reference i)) :
    D.primes.Often (σ + 3 * τ₁) (fun i =>
      ∀ E : Ω → ZMod (D.prime i ^ j),
        D.regular (D.prime i ^ j) E →
        dist (D.target i j E) (reference i) ≤ e + δ + 4 + c) ∧
    (∀ V : Ω → ℤ, D.admissible V → Bounded V (m : ℝ) →
      ∃ b : U,
        D.rational.IsRat b (R + lam * t ^ 2 + 2) (B + lam ^ 138) ∧
        D.Lift n j (σ + 2 * τ₁) (e + δ + 4) b V) := by
  have key : ∀ V : Ω → ℤ, D.admissible V → Bounded V (m : ℝ) →
      ∃ b : U,
        D.rational.IsRat b (R + lam * t ^ 2 + 2) (B + lam ^ 138) ∧
        D.Lift n j (σ + 2 * τ₁) (e + δ + 4) b V :=
    D.rational_approximation hj hlam hτ₁ hτ hR hu hbase H
  refine ⟨?_, key⟩
  let V₀ : Ω → ℤ := fun ω => ((seed ω).val : ℤ)
  have hsize₀ : Bounded V₀ (m : ℝ) :=
    representative_bound seed
  obtain ⟨b, hb, hlift⟩ := key V₀ hseed hsize₀
  let E₀ : ∀ i, Ω → ZMod (D.prime i ^ n) :=
    fun i => Classical.choose (htests V₀ hseed i)
  have hE₀ : ∀ i, D.Test i n (E₀ i) V₀ :=
    fun i => Classical.choose_spec (htests V₀ hseed i)
  have hall := D.uniform_target_bound hj reference E₀ hE₀ hlift
    (hcopy b hb) hconj
  have hbudget : σ + 2 * τ₁ + τ₃ ≤ σ + 3 * τ₁ := by
    calc
      σ + 2 * τ₁ + τ₃ ≤ σ + 2 * τ₁ + τ₁ :=
        add_le_add_right hτ _
      _ = σ + 3 * τ₁ := by ring
  exact D.primes.often_mono hall hbudget (fun _ h => h)

end ApproximationData

/-! ## Two-index induction -/

/-- A triangular array of approximation assertions.
The successor at `(k + 1, j + 1)` uses both adjacent assertions in row `k`. -/
structure TriangularSteps (n : ℕ) (P : ℕ → ℕ → Prop) : Prop where
  zero : ∀ j, j ≤ n → P 0 j
  succ : ∀ k j, k ≤ j → j + 1 ≤ n →
    P k (j + 1) → P k j → P (k + 1) (j + 1)

-- Project 11 · P.M90697 · lines 27–33
/-- Propagate each row through the full triangle `k ≤ j ≤ n`. -/
theorem triangular_induction {n : ℕ} {P : ℕ → ℕ → Prop}
    (H : TriangularSteps n P) :
    ∀ k j, k ≤ j → j ≤ n → P k j := by
  intro k
  induction k with
  | zero =>
      intro j _ hj
      exact H.zero j hj
  | succ k ih =>
      intro j hk hj
      cases j with
      | zero =>
          exact False.elim (Nat.not_succ_le_zero k hk)
      | succ j =>
          have hkj : k ≤ j := Nat.le_of_succ_le_succ hk
          have hjn : j ≤ n := (Nat.le_succ j).trans hj
          exact H.succ k j hkj hj
            (ih (j + 1) (hkj.trans (Nat.le_succ j)) hj)
            (ih j hkj hjn)

-- Project 11 · P.M90697 · lines 27–34
/-- Extract the diagonal assertion at the requested level. -/
theorem diagonal_induction {n : ℕ} {P : ℕ → ℕ → Prop}
    (H : TriangularSteps n P) {j : ℕ} (hj : j ≤ n) :
    P j j :=
  triangular_induction H j j le_rfl hj

/-- A choice of a compatible lower-level family and its numerical data. -/
structure LinkedFamily (ι : Type*)
    (Lower : ι → Type*) (Numerical : ι → Type*)
    (linked : ∀ i, Lower i → Prop) where
  lower : ∀ i, Lower i
  numerical : ∀ i, Numerical i
  compatible : ∀ i, linked i (lower i)

-- Project 11 · P.M90697 · lines 21–26
/-- Make the lower-level choices once, before constructing the array. -/
theorem exists_linked_family {ι : Type*}
    {Lower : ι → Type*} {Numerical : ι → Type*}
    {linked : ∀ i, Lower i → Prop}
    (hlower : ∀ i, ∃ L : Lower i, linked i L)
    (hnum : ∀ i, Nonempty (Numerical i)) :
    Nonempty (LinkedFamily ι Lower Numerical linked) := by
  exact ⟨{
    lower := fun i => Classical.choose (hlower i)
    numerical := fun i => Classical.choice (hnum i)
    compatible := fun i => Classical.choose_spec (hlower i)
  }⟩

namespace ApproximationData

variable {ι Ω U X : Type*} [MetricSpace X]
variable (D : ApproximationData ι Ω U X)

/-- The exact rational and lift budgets at the diagonal. -/
def DiagonalApproximation (n j : ℕ) (t lam ε : ℝ)
    (V : Ω → ℤ) : Prop :=
  ∃ y : U, D.rational.IsRat y (t + 1) (lam ^ 256) ∧
    D.Lift n j ε ε y V

-- Project 11 · P.M90697 · lines 16–34
/-- Select the linked family, construct its triangular array, and apply
the small-model estimate on the diagonal. -/
theorem diagonal_approximation
    {Lower : ι → Type*} {Numerical : ι → Type*}
    {linked : ∀ i, Lower i → Prop}
    {n j : ℕ} {t lam ε : ℝ} {size : ℕ → ℝ}
    (hlower : ∀ i, ∃ L : Lower i, linked i L)
    (hnum : ∀ i, Nonempty (Numerical i))
    (P : LinkedFamily ι Lower Numerical linked → ℕ → ℕ → Prop)
    (zero : ∀ T j, j ≤ n → P T 0 j)
    (succ : ∀ T k j, k ≤ j → j + 1 ≤ n →
      P T k (j + 1) → P T k j → P T (k + 1) (j + 1))
    (small : ∀ T j, j ≤ n → P T j j →
      ∀ V : Ω → ℤ, D.admissible V → Bounded V (size j) →
        D.DiagonalApproximation n j t lam ε V)
    (hj : j ≤ n)
    (V : Ω → ℤ) (hV : D.admissible V)
    (hsize : Bounded V (size j)) :
    D.DiagonalApproximation n j t lam ε V := by
  obtain ⟨T⟩ := exists_linked_family hlower hnum
  have steps : TriangularSteps n (P T) :=
    ⟨zero T, succ T⟩
  have hall : ∀ k j, k ≤ j → j ≤ n → P T k j :=
    triangular_induction steps
  exact small T j hj (hall j j le_rfl hj) V hV hsize

end ApproximationData

/-! ## Exponential size and final error estimates -/

-- Project 11 · P.M90697 · lines 45–47
/-- A product of powers of numbers at least one is at least one. -/
theorem approximation_base_one {a b base : ℝ} {r q : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hbase : a ^ r * b ^ q ≤ base) :
    1 ≤ base := by
  have har : 1 ≤ a ^ r := one_le_pow₀ ha
  have hbq : 1 ≤ b ^ q := one_le_pow₀ hb
  exact (one_le_mul_of_one_le_of_one_le har hbq).trans hbase

-- Project 11 · P.M90697 · lines 48–52
/-- Convert the logarithmic size condition into the exact bound
`base ^ exponent + 2` used by the diagonal construction. -/
theorem exponential_size_bound {z base : ℝ} {exponent : ℕ}
    (hone : 1 ≤ base)
    (hz : z ≤ (30 : ℝ) * Real.log base)
    (hex : 30 ≤ exponent) :
    Real.exp z ≤ base ^ exponent + 2 := by
  have hpos : 0 < base := by nlinarith
  calc
    Real.exp z ≤ Real.exp ((30 : ℕ) * Real.log base) := by
      apply Real.exp_le_exp.mpr
      simpa using hz
    _ = base ^ 30 := by
      rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ base ^ exponent := pow_le_pow_right₀ hone hex
    _ ≤ base ^ exponent + 2 := by nlinarith

-- Project 11 · P.M90697 · lines 48–54
/-- The integer model inherits the exponential size estimate. -/
theorem exponential_model_bound {Ω : Type*}
    {z base : ℝ} {exponent : ℕ} {V : Ω → ℤ}
    (hone : 1 ≤ base)
    (hz : z ≤ (30 : ℝ) * Real.log base)
    (hex : 30 ≤ exponent)
    (hmodel : ∀ ω, |(V ω : ℝ)| ≤ Real.exp z) :
    ApproximationData.Bounded V (base ^ exponent + 2) := by
  intro ω
  exact (hmodel ω).trans (exponential_size_bound hone hz hex)

-- Project 11 · P.M90697 · lines 44–56
/-- Both diagonal errors obey the level-one bound.
Their sum obeys the corresponding doubled bound. -/
theorem diagonal_error_bounds {ε₁ ε₆ : ℝ}
    (hpos : 0 ≤ ε₆) (horder : ε₆ ≤ ε₁) :
    0 ≤ ε₁ ∧ ε₆ ≤ ε₁ ∧
    ε₆ + ε₆ ≤ 2 * ε₁ ∧ ε₆ ≤ 2 * ε₁ := by
  constructor
  · nlinarith
  constructor
  · exact horder
  constructor <;> nlinarith

namespace ApproximationData

variable {ι Ω U X : Type*} [MetricSpace X]
variable (D : ApproximationData ι Ω U X)

-- Project 11 · P.M90697 · lines 38–56
/-- Assemble the diagonal approximation for a model of exponential size.
The input bound is `z ≤ 30 * log base`. The two lift budgets are both the
level-six tolerance. -/
theorem exponential_diagonal_approximation
    {Lower : ι → Type*} {Numerical : ι → Type*}
    {linked : ∀ i, Lower i → Prop}
    {n j : ℕ} {t lam ε₆ z base : ℝ}
    (exponent : ℕ → ℕ)
    (hlower : ∀ i, ∃ L : Lower i, linked i L)
    (hnum : ∀ i, Nonempty (Numerical i))
    (P : LinkedFamily ι Lower Numerical linked → ℕ → ℕ → Prop)
    (zero : ∀ T j, j ≤ n → P T 0 j)
    (succ : ∀ T k j, k ≤ j → j + 1 ≤ n →
      P T k (j + 1) → P T k j → P T (k + 1) (j + 1))
    (small : ∀ T j, j ≤ n → P T j j →
      ∀ V : Ω → ℤ, D.admissible V →
        Bounded V (base ^ exponent j + 2) →
        D.DiagonalApproximation n j t lam ε₆ V)
    (hj : j ≤ n)
    (hone : 1 ≤ base)
    (hz : z ≤ (30 : ℝ) * Real.log base)
    (hex : 30 ≤ exponent j)
    (V : Ω → ℤ) (hV : D.admissible V)
    (hmodel : ∀ ω, |(V ω : ℝ)| ≤ Real.exp z) :
    ∃ y : U, D.rational.IsRat y (t + 1) (lam ^ 256) ∧
      D.Lift n j ε₆ ε₆ y V := by
  have hsize : Bounded V (base ^ exponent j + 2) :=
    exponential_model_bound hone hz hex hmodel
  exact D.diagonal_approximation
    (size := fun l => base ^ exponent l + 2)
    hlower hnum P zero succ small hj V hV hsize

-- Project 11 · P.M90697 · lines 38–56
/-- Transfer the diagonal approximation to a comparison target.

The comparison consumes one additional exceptional-set budget and one
additional metric budget. Both totals are at most twice the level-one
tolerance. -/
theorem diagonal_target_comparison
    {n j : ℕ} {t lam ε₁ ε₆ : ℝ} {V : Ω → ℤ}
    (hpos : 0 ≤ ε₆) (horder : ε₆ ≤ ε₁)
    (hdiag : D.DiagonalApproximation n j t lam ε₆ V)
    (target : ι → X)
    (hcompare : D.primes.Often ε₆ (fun i =>
      ∃ E : Ω → ZMod (D.prime i ^ n),
        D.Test i n E V ∧
        dist (D.upperTarget i n j E) (target i) ≤ ε₆)) :
    ∃ y : U, D.rational.IsRat y (t + 1) (lam ^ 256) ∧
      D.primes.Often (2 * ε₁)
        (fun i => dist (D.realize i y) (target i) ≤ 2 * ε₁) := by
  obtain ⟨y, hy, hlift⟩ := hdiag
  have hsum := (diagonal_error_bounds hpos horder).2.2.1
  refine ⟨y, hy, ?_⟩
  apply D.primes.often_mono (D.primes.often_and hlift hcompare) hsum
  intro i hi
  obtain ⟨E, hE, hdist⟩ := hi.2
  calc
    dist (D.realize i y) (target i) ≤
        dist (D.realize i y) (D.upperTarget i n j E) +
          dist (D.upperTarget i n j E) (target i) :=
      dist_triangle _ _ _
    _ ≤ ε₆ + ε₆ := add_le_add (hi.1 E hE) hdist
    _ ≤ 2 * ε₁ := hsum

-- Project 11 · P.M90697 · lines 16–34 and 38–56
/-- Complete the two-index construction and the final metric comparison
from the zero row, adjacent-row successor, and small-model estimate. -/
theorem rational_diagonal_assembly
    {Lower : ι → Type*} {Numerical : ι → Type*}
    {linked : ∀ i, Lower i → Prop}
    {n j : ℕ} {t lam ε₁ ε₆ z base : ℝ}
    (exponent : ℕ → ℕ)
    (hlower : ∀ i, ∃ L : Lower i, linked i L)
    (hnum : ∀ i, Nonempty (Numerical i))
    (P : LinkedFamily ι Lower Numerical linked → ℕ → ℕ → Prop)
    (zero : ∀ T j, j ≤ n → P T 0 j)
    (succ : ∀ T k j, k ≤ j → j + 1 ≤ n →
      P T k (j + 1) → P T k j → P T (k + 1) (j + 1))
    (small : ∀ T j, j ≤ n → P T j j →
      ∀ V : Ω → ℤ, D.admissible V →
        Bounded V (base ^ exponent j + 2) →
        D.DiagonalApproximation n j t lam ε₆ V)
    (hj : j ≤ n)
    (hone : 1 ≤ base)
    (hz : z ≤ (30 : ℝ) * Real.log base)
    (hex : 30 ≤ exponent j)
    (V : Ω → ℤ) (hV : D.admissible V)
    (hmodel : ∀ ω, |(V ω : ℝ)| ≤ Real.exp z)
    (hpos : 0 ≤ ε₆) (horder : ε₆ ≤ ε₁)
    (target : ι → X)
    (hcompare : D.primes.Often ε₆ (fun i =>
      ∃ E : Ω → ZMod (D.prime i ^ n),
        D.Test i n E V ∧
        dist (D.upperTarget i n j E) (target i) ≤ ε₆)) :
    ∃ y : U, D.rational.IsRat y (t + 1) (lam ^ 256) ∧
      D.primes.Often (2 * ε₁)
        (fun i => dist (D.realize i y) (target i) ≤ 2 * ε₁) := by
  have hdiag : D.DiagonalApproximation n j t lam ε₆ V :=
    D.exponential_diagonal_approximation exponent hlower hnum P
      zero succ small hj hone hz hex V hV hmodel
  exact D.diagonal_target_comparison hpos horder hdiag target hcompare

end ApproximationData

end RationalAbcReading.Lifts.RationalApproxStep
