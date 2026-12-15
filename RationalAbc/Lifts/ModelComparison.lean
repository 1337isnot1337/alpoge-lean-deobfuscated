import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-!
# Independent evaluation and comparison of lift models

MIT Project 11 source map.

* `P.M70643`, lines 12–27 and 31–98.
  `evaluate_independent_input` uses an integer correction, a union
  bound, and contraction under conditioning.
* `P.M12213`, lines 13–19, 22–33, 35–61, and 65–139.
  `compare_model_to_reference` uses two independent uniform draws
  and the integer carry of their modular sum.
* `P.M94300`, lines 8–106.
  `compare_approximation_to_model` replaces a conditioned reference
  by an independent evaluation and transfers the distance estimate.

`DrawSystem` and `DrawLaws` below specify the probability and filtration
interfaces used across the three comparison theorems so each argument
stands independently with explicit numerical hypotheses.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

namespace ModelComparison

/-! ## Draws and conditioning -/

/-- Two observations combined into one observation. -/
def joint {Ω α β : Type} (A : Ω → α) (B : Ω → β) :
    Ω → α × β :=
  fun sample => (A sample, B sample)

/-- The first observation is determined by the second observation. -/
def FactorsThrough {Ω α β : Type} (A : Ω → α) (B : Ω → β) : Prop :=
  ∀ sample other, B sample = B other → A sample = A other

theorem factors_refl {Ω α : Type} (A : Ω → α) :
    FactorsThrough A A :=
  fun _ _ equality => equality

theorem factors_first {Ω α β : Type} (A : Ω → α) (B : Ω → β) :
    FactorsThrough A (joint A B) :=
  fun _ _ equality => congrArg Prod.fst equality

theorem factors_second {Ω α β : Type} (A : Ω → α) (B : Ω → β) :
    FactorsThrough B (joint A B) :=
  fun _ _ equality => congrArg Prod.snd equality

theorem FactorsThrough.trans {Ω α β γ : Type}
    {A : Ω → α} {B : Ω → β} {T : Ω → γ}
    (first : FactorsThrough A B) (second : FactorsThrough B T) :
    FactorsThrough A T :=
  fun sample other equality =>
    first sample other (second sample other equality)

theorem FactorsThrough.joint {Ω α β γ : Type}
    {A : Ω → α} {B : Ω → β} {T : Ω → γ}
    (first : FactorsThrough A T) (second : FactorsThrough B T) :
    FactorsThrough (ModelComparison.joint A B) T := by
  intro sample other equality
  exact Prod.ext (first sample other equality) (second sample other equality)

theorem FactorsThrough.comp {Ω α β γ : Type}
    {A : Ω → α} {B : Ω → β}
    (determined : FactorsThrough A B) (f : α → γ) :
    FactorsThrough (f ∘ A) B :=
  fun sample other equality =>
    congrArg f (determined sample other equality)

/-- The canonical integer representative of a modular observation. -/
def representative {Ω : Type} {k : ℕ} (E : Ω → ZMod k) : Ω → ℤ :=
  fun sample => (E sample).val

/-- Reduction of an integer observation modulo `k`. -/
def reduce {Ω : Type} (k : ℕ) (V : Ω → ℤ) : Ω → ZMod k :=
  fun sample => (V sample : ZMod k)

/-- Translation of a modular observation by an integer observation. -/
def translate {Ω : Type} {Q : ℕ}
    (X : Ω → ZMod Q) (V : Ω → ℤ) : Ω → ZMod Q :=
  fun sample => X sample + (V sample : ZMod Q)

/-- Pointwise modular addition of two observations. -/
def addDraw {Ω : Type} {k : ℕ}
    (A E : Ω → ZMod k) : Ω → ZMod k :=
  fun sample => A sample + E sample

/-- Change the modulus by taking the canonical representative first. -/
def changeModulus {Q : ℕ} (k : ℕ) (entry : ZMod Q) : ZMod k :=
  (entry.val : ZMod k)

theorem reduce_representative {Ω : Type} {k : ℕ} [NeZero k]
    (E : Ω → ZMod k) :
    reduce k (representative E) = E := by
  funext sample
  simp [reduce, representative]

theorem representative_factors {Ω : Type} {k : ℕ}
    (E : Ω → ZMod k) :
    FactorsThrough (representative E) E := by
  intro sample other equality
  simp [representative, equality]

theorem factors_representative {Ω : Type} {k : ℕ} [NeZero k]
    (E : Ω → ZMod k) :
    FactorsThrough E (representative E) := by
  intro sample other equality
  have reduced := congrArg (Int.cast : ℤ → ZMod k) equality
  simpa [representative] using reduced

theorem translate_factors {Ω α : Type} {Q : ℕ}
    {T : Ω → α} {X : Ω → ZMod Q} {V : Ω → ℤ}
    (first : FactorsThrough X T) (second : FactorsThrough V T) :
    FactorsThrough (translate X V) T := by
  intro sample other equality
  simp [translate, first sample other equality, second sample other equality]

theorem addDraw_factors {Ω α : Type} {k : ℕ}
    {T : Ω → α} {A E : Ω → ZMod k}
    (first : FactorsThrough A T) (second : FactorsThrough E T) :
    FactorsThrough (addDraw A E) T := by
  intro sample other equality
  simp [addDraw, first sample other equality, second sample other equality]

/-- Operations on observations and points of the metric cone. -/
structure DrawSystem (Ω G X : Type) [MetricSpace X] [MetricCone X] where
  probability : (Ω → Prop) → ℝ
  IsLocal : {α : Type} → (Ω → α) → Prop
  Uniform : {α : Type} → (Ω → α) → Prop
  Independent : {α β : Type} → (Ω → α) → (Ω → β) → Prop
  reindex : G → Ω → Ω
  act : G → X → X
  condition : {α : Type} → (Ω → α) → X → X
  reference : {α : Type} → (Ω → α) → X
  Simple : X → Prop
  Controlled : {α : Type} → ((Ω → α) → X) → ℝ≥0 → Prop

variable {Ω G X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]

namespace DrawSystem

variable (C : DrawSystem Ω G X)

/-- Apply a change of sample coordinates to an observation. -/
def pull {α : Type} (g : G) (A : Ω → α) : Ω → α :=
  A ∘ C.reindex g

/-- A cone point is fixed by every change of coordinates fixing `T`. -/
def Fixed {α : Type} (T : Ω → α) (a : X) : Prop :=
  ∀ g : G, C.pull g T = T → C.act g a = a

/-- Equivariance on uniform observations. -/
def Equivariant {α : Type} (f : (Ω → α) → X) : Prop :=
  ∀ (g : G) (A : Ω → α), C.Uniform A →
    C.act g (f A) = f (C.pull g A)

/-- The discrepancy probability of two observations. -/
def disagreement {α : Type} (A B : Ω → α) : ℝ :=
  C.probability fun sample => A sample ≠ B sample

/-- The scaled reference map. -/
def scaledReference {α : Type} (l : ℝ≥0) (A : Ω → α) : X :=
  l • C.reference A

/-- The unconditioned point associated with an integer input. -/
def raw {Δ : Type} {Q : ℕ}
    (Z : Ω → Δ) (x : Δ → ZMod Q) (a : X) (l : ℝ≥0)
    (V : Ω → ℤ) : X :=
  a ⊞₂ C.scaledReference l (translate (x ∘ Z) V)

/-- The conditioned reference for an integer input. -/
def evaluation {Δ : Type} {Q : ℕ}
    (Z : Ω → Δ) (x : Δ → ZMod Q) (a : X) (l : ℝ≥0)
    (V : Ω → ℤ) : X :=
  C.condition V (C.raw Z x a l V)

/-- A model agrees with conditioned evaluation on independent inputs. -/
structure IsModel {Δ : Type} {Q k : ℕ}
    (Z : Ω → Δ) (x : Δ → ZMod Q) (a : X) (l : ℝ≥0)
    (Y : (Ω → ZMod k) → X) : Prop where
  equivariant : C.Equivariant Y
  independent : ∀ E : Ω → ZMod k, C.Uniform E → C.Independent E Z →
    Y E = C.evaluation Z x a l (representative E)

/-- An equivariant approximation has simple values on uniform draws. -/
structure IsApproximation {k : ℕ}
    (r : (Ω → ZMod k) → X) : Prop where
  equivariant : C.Equivariant r
  simple : ∀ A : Ω → ZMod k, C.Uniform A → C.Simple (r A)

/-- The comparison is required for every uniform pair of inputs. -/
def Comparison {k : ℕ} (first second : (Ω → ZMod k) → X)
    (bound : ℝ) : Prop :=
  ∀ A E : Ω → ZMod k, C.Uniform (joint A E) →
    dist (first (addDraw A E) ⊞₂ second E)
      (first A ⊞₂ second E) ≤ bound

end DrawSystem

/-! ## Probability and filtration interface

These laws separate the imported probability, entropy, and filtration
results from the comparison arguments. No field states any of the
three comparison conclusions.
-/

structure DrawLaws (C : DrawSystem Ω G X) : Prop where
  probability_mono :
    ∀ {A B : Ω → Prop}, (∀ sample, A sample → B sample) →
      C.probability A ≤ C.probability B
  probability_union :
    ∀ {A B D : Ω → Prop},
      (∀ sample, ¬ A sample → ¬ B sample → ¬ D sample) →
      C.probability D ≤ C.probability A + C.probability B
  probability_pull :
    ∀ (g : G) (event : Ω → Prop),
      C.probability (event ∘ C.reindex g) = C.probability event
  local_uniform :
    ∀ {α : Type} {A : Ω → α}, C.Uniform A → C.IsLocal A
  local_joint :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.IsLocal A → C.IsLocal B → C.IsLocal (joint A B)
  local_factor :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.IsLocal B → FactorsThrough A B → C.IsLocal A
  fresh :
    ∀ (α : Type) [Fintype α] [Nonempty α]
      {β : Type} {T : Ω → β}, C.IsLocal T →
      ∃ A : Ω → α, C.Uniform A ∧ C.Independent A T
  independent_symm :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.Independent A B → C.Independent B A
  independent_factor :
    ∀ {α β γ : Type} {A : Ω → α} {B : Ω → β} {T : Ω → γ},
      C.Independent A T → FactorsThrough B A → C.Independent B T
  independent_split :
    ∀ {α β γ : Type} {A : Ω → α} {B : Ω → β} {T : Ω → γ},
      C.Independent A B → C.Independent (joint A B) T →
      C.Independent A (joint B T)
  independent_pair :
    ∀ {α β γ : Type} {A : Ω → α} {B : Ω → β} {T : Ω → γ},
      C.Independent A (joint B T) → C.Independent B T →
      C.Independent (joint A B) T
  uniform_joint :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.Uniform A → C.Uniform B → C.Independent A B →
      C.Uniform (joint A B)
  uniform_components :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.Uniform (joint A B) →
      C.Uniform A ∧ C.Uniform B ∧ C.Independent A B
  uniform_pull :
    ∀ {α : Type} (g : G) {A : Ω → α},
      C.Uniform A → C.Uniform (C.pull g A)
  uniform_transport :
    ∀ {α : Type} {A B : Ω → α},
      C.Uniform A → C.Uniform B → ∃ g : G, C.pull g A = B
  uniform_shift :
    ∀ {k : ℕ} [NeZero k] {α : Type}
      {A : Ω → ZMod k} {T : Ω → α} {B : Ω → ZMod k},
      C.Uniform A → C.Independent A T → FactorsThrough B T →
      C.Uniform (addDraw A B) ∧ C.Independent (addDraw A B) T
  uniform_translate :
    ∀ {Q : ℕ} [NeZero Q] {α : Type}
      {A : Ω → ZMod Q} {T : Ω → α} {V : Ω → ℤ},
      C.Uniform A → C.Independent A T → FactorsThrough V T →
      C.Uniform (translate A V) ∧ C.Independent (translate A V) T
  wrap_probability :
    ∀ {Q : ℕ} [NeZero Q] {A : Ω → ZMod Q} {V : Ω → ℤ}
      {m : ℝ}, C.Uniform A → C.Independent A V →
      (∀ sample, |(V sample : ℝ)| ≤ m) →
      C.probability (fun sample =>
        representative (translate A V) sample ≠
          representative A sample + V sample) ≤ 2 * m / (Q : ℝ)
  act_distance :
    ∀ (g : G) (a b : X), dist (C.act g a) (C.act g b) = dist a b
  act_box :
    ∀ (g : G) (a b : X), C.act g (a ⊞₂ b) = C.act g a ⊞₂ C.act g b
  act_scale :
    ∀ (g : G) (l : ℝ≥0) (a : X), C.act g (l • a) = l • C.act g a
  box_comm :
    ∀ a b : X, a ⊞₂ b = b ⊞₂ a
  box_distance :
    ∀ a b c d : X,
      dist (a ⊞₂ b) (c ⊞₂ d) ≤ dist a c + dist b d
  fixed_scale :
    ∀ {α : Type} {T : Ω → α} {a : X} (l : ℝ≥0),
      C.Fixed T a → C.Fixed T (l • a)
  fixed_box :
    ∀ {α : Type} {T : Ω → α} {a b : X},
      C.Fixed T a → C.Fixed T b → C.Fixed T (a ⊞₂ b)
  simple_scale :
    ∀ {a : X} (l : ℝ≥0), C.Simple a → C.Simple (l • a)
  independent_assoc :
    ∀ {α β : Type} {A : Ω → α} {T : Ω → β} {a b c : X},
      C.Independent A T → C.Simple a → C.Fixed A a →
      C.Fixed T b → C.Fixed T c →
      a ⊞₂ (b ⊞₂ c) = (a ⊞₂ b) ⊞₂ c
  condition_distance :
    ∀ {α : Type} (T : Ω → α) (a b : X),
      dist (C.condition T a) (C.condition T b) ≤ dist a b
  condition_equivariant :
    ∀ {α : Type} (g : G) (T : Ω → α) (a : X),
      C.act g (C.condition T a) =
        C.condition (C.pull g T) (C.act g a)
  condition_fixed :
    ∀ {α : Type} (T : Ω → α) (a : X), C.Fixed T (C.condition T a)
  condition_same :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      FactorsThrough A B → FactorsThrough B A →
      ∀ a : X, C.condition A a = C.condition B a
  condition_independent :
    ∀ {α β γ : Type} {Z : Ω → α} {T : Ω → β} {A : Ω → γ}
      {a : X}, C.Independent Z T → FactorsThrough A T →
      C.Fixed (joint Z A) a → C.condition T a = C.condition A a
  condition_box :
    ∀ {α β γ : Type} {A : Ω → α} {T : Ω → β} {E : Ω → γ}
      {a b : X}, C.Independent A T → FactorsThrough E T →
      C.Simple a → C.Fixed A a → C.Fixed T b →
      C.condition (joint A E) (a ⊞₂ b) = a ⊞₂ C.condition E b
  reference_equivariant :
    ∀ {α : Type} (g : G) {A : Ω → α}, C.IsLocal A →
      C.act g (C.reference A) = C.reference (C.pull g A)
  reference_fixed :
    ∀ {α : Type} {A : Ω → α}, C.IsLocal A → C.Fixed A (C.reference A)
  reference_simple :
    ∀ {α : Type} {A : Ω → α}, C.Uniform A → C.Simple (C.reference A)
  reference_same :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      FactorsThrough A B → FactorsThrough B A →
      C.reference A = C.reference B
  reference_joint :
    ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
      C.Independent A B → ∀ l : ℝ≥0,
      C.scaledReference l (joint A B) =
        C.scaledReference l A ⊞₂ C.scaledReference l B
  reference_controlled :
    ∀ {α : Type} (l : ℝ≥0),
      C.Controlled (fun A : Ω → α => C.scaledReference l A) l
  entropy_distance :
    ∀ {α : Type} [Fintype α] {f : (Ω → α) → X}
      {l : ℝ≥0} {A B : Ω → α} {error : ℝ},
      C.Equivariant f → C.Controlled f l →
      C.Uniform A → C.Uniform B →
      C.disagreement A B ≤ error → error ≤ 1 / 2 →
      dist (f A) (f B) ≤
        4 * (l : ℝ) *
          Real.sqrt (Real.binEntropy error +
            error * Real.log (Fintype.card α))
  absorb_shift :
    ∀ {k Q : ℕ} [NeZero k] [NeZero Q]
      {r : (Ω → ZMod k) → X} {l : ℝ≥0}
      {D : Ω → ZMod k} {B : Ω → ZMod Q},
      C.Equivariant r → C.Controlled r l →
      C.Uniform D → C.Independent D B →
      ∀ f : ZMod Q → ZMod k,
      r (addDraw D (f ∘ B)) ⊞₂ C.scaledReference l B =
        r D ⊞₂ C.scaledReference l B

/-! ## Numerical assumptions -/

/-- The numerical consequences used in the entropy estimates. -/
structure Parameters (p n : ℕ) (l : ℝ≥0) (J : ℝ) : Prop where
  log_bound : (n : ℝ) * Real.log p ≤ J
  large : 16 ≤ J
  entropy :
    4 * (l : ℝ) *
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) +
        2 * J⁻¹ ^ 3 * J) ≤ 1

/-- Size hypotheses for the two modular alphabets. -/
structure Sizes (p j Q : ℕ) (m J : ℝ) : Prop where
  residue_bound : 2 * (p : ℝ) ^ j ≤ m
  modulus_bound : m * J ^ 5 ≤ (Q : ℝ)
  log_bound : Real.log Q ≤ J

/-- The data on which the model is based. -/
structure Setup (C : DrawSystem Ω G X) {Δ : Type} {Q : ℕ}
    (p j : ℕ) (Z : Ω → Δ) (x : Δ → ZMod Q)
    (a : X) (m J : ℝ) : Prop where
  localDraw : C.IsLocal Z
  uniform : C.Uniform (x ∘ Z)
  fixed : C.Fixed Z a
  size : Sizes p j Q m J

/-- An available coordinate change implements a bounded integer
correction divisible by the small modulus. -/
def CorrectionProperty (C : DrawSystem Ω G X) {Δ : Type} {Q : ℕ}
    (p j : ℕ) (Z : Ω → Δ) (x : Δ → ZMod Q)
    (a : X) (m d J : ℝ) : Prop :=
  ∀ {α : Type} (T : Ω → α) (S : α → ℤ),
    C.Independent T Z →
    (∀ sample,
      |(S (T sample) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T sample)) →
    ∃ g : G, (C.pull g T = T ∧
      C.disagreement (C.pull g (x ∘ Z))
        (translate (x ∘ Z) (S ∘ T)) ≤ J⁻¹ ^ 3) ∧
      dist (C.act g a) a ≤ d

/-- A coordinate change can make the input pair independent of the
base observation while preserving the integer input. -/
def IndependentReplacement (C : DrawSystem Ω G X) {Δ : Type}
    (k : ℕ) (Z : Ω → Δ) : Prop :=
  ∀ (V : Ω → ℤ) (E : Ω → ZMod k),
    C.IsLocal V → C.Independent V Z → C.IsLocal E →
    ∃ g : G, C.pull g V = V ∧ C.Independent (joint (C.pull g E) V) Z

section Numerical

variable {p n j Q : ℕ} {l : ℝ≥0} {J m : ℝ}

-- MIT Project 11 · P.M70643 · lines 15–20.
-- MIT Project 11 · P.M12213 · lines 39–52.
-- MIT Project 11 · P.M94300 · lines 38–45.
theorem inverse_error_bounds (large : 16 ≤ J) :
    0 ≤ J⁻¹ ^ 3 ∧
    2 * J⁻¹ ^ 3 ≤ 1 / 2 ∧
    J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 ∧
    J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := by
  have positive : 0 < J := by linarith
  have nonnegative : 0 ≤ J⁻¹ := inv_nonneg.mpr positive.le
  have inverse : J⁻¹ ≤ (16 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) large
  have atMostOne : J⁻¹ ≤ 1 :=
    inverse.trans (by norm_num)
  have cube : J⁻¹ ^ 3 ≤ (16 : ℝ)⁻¹ ^ 3 :=
    pow_le_pow_left₀ nonnegative inverse 3
  refine ⟨pow_nonneg nonnegative _, ?_, ?_, ?_⟩
  · calc
      2 * J⁻¹ ^ 3 ≤ 2 * (16 : ℝ)⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left cube (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  · exact pow_le_pow_of_le_one nonnegative atMostOne (by norm_num)
  · exact pow_le_pow_of_le_one nonnegative atMostOne (by norm_num)

-- MIT Project 11 · P.M94300 · lines 74–78.
theorem log_residue_card [Fact p.Prime] [NeZero p]
    (parameters : Parameters p n l J) (index : j ≤ n) :
    Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have primeLower : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_le
  have logNonnegative := Real.log_nonneg primeLower
  exact (mul_le_mul_of_nonneg_right
    (show (j : ℝ) ≤ n by exact_mod_cast index)
    logNonnegative).trans parameters.log_bound

-- MIT Project 11 · P.M12213 · lines 35–61.
theorem product_entropy_bound [Fact p.Prime] [NeZero p] [NeZero Q]
    (parameters : Parameters p n l J) (index : j ≤ n)
    (logBound : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
    4 * (l : ℝ) *
      Real.sqrt (Real.binEntropy (J⁻¹ ^ 3) +
        J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨cubeNonnegative, doubleBound, -, -⟩ :=
    inverse_error_bounds parameters.large
  have residueLog := log_residue_card parameters index
  have productLog :
      Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    have secondLog : Real.log (Fintype.card (ZMod Q)) ≤ J := by
      rw [ZMod.card]
      exact logBound
    calc
      _ ≤ J + J := add_le_add residueLog secondLog
      _ = 2 * J := by ring
  have cubeBound : J⁻¹ ^ 3 ≤ 1 / 2 := by
    linarith only [cubeNonnegative, doubleBound]
  have doubleNonnegative : 0 ≤ 2 * J⁻¹ ^ 3 :=
    mul_nonneg (by norm_num) cubeNonnegative
  have cubeDouble : J⁻¹ ^ 3 ≤ 2 * J⁻¹ ^ 3 := by
    linarith only [cubeNonnegative]
  have entropyMono :
      Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) := by
    apply Real.binEntropy_strictMonoOn.monotoneOn
    · constructor
      · exact cubeNonnegative
      · simpa only [one_div] using cubeBound
    · constructor
      · exact doubleNonnegative
      · simpa only [one_div] using doubleBound
    · exact cubeDouble
  have inside :
      J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤
        2 * J⁻¹ ^ 3 * J := by
    calc
      _ ≤ J⁻¹ ^ 3 * (2 * J) :=
        mul_le_mul_of_nonneg_left productLog cubeNonnegative
      _ = _ := by ring
  have root := Real.sqrt_le_sqrt (add_le_add entropyMono inside)
  refine ⟨cubeBound, ?_⟩
  exact (mul_le_mul_of_nonneg_left root
    (show 0 ≤ 4 * (l : ℝ) by positivity)).trans parameters.entropy

-- MIT Project 11 · P.M94300 · lines 66–71.
theorem wrap_error_bound [NeZero Q]
    (parameters : Parameters p n l J) (sizes : Sizes p j Q m J) :
    2 * m / (Q : ℝ) ≤ 2 * J⁻¹ ^ 3 := by
  have positive : 0 < J := by linarith [parameters.large]
  have modulusPositive : (0 : ℝ) < Q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have inverseNonnegative : 0 ≤ J⁻¹ := inv_nonneg.mpr positive.le
  have fifth := (inverse_error_bounds parameters.large).2.2.2
  have cancel : J⁻¹ ^ 5 * J ^ 5 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ positive.ne', one_pow]
  have scaled :=
    mul_le_mul_of_nonneg_left sizes.modulus_bound
      (pow_nonneg inverseNonnegative 5)
  have smaller : m ≤ J⁻¹ ^ 5 * (Q : ℝ) := by
    calc
      m = m * (J⁻¹ ^ 5 * J ^ 5) := by rw [cancel, mul_one]
      _ = J⁻¹ ^ 5 * (m * J ^ 5) := by ring
      _ ≤ _ := scaled
  have smaller' : m ≤ J⁻¹ ^ 3 * (Q : ℝ) :=
    smaller.trans (mul_le_mul_of_nonneg_right fifth modulusPositive.le)
  calc
    2 * m / (Q : ℝ) ≤
        (2 * (J⁻¹ ^ 3 * (Q : ℝ))) / (Q : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left smaller' (by norm_num))
        modulusPositive.le
    _ = 2 * J⁻¹ ^ 3 := by
      apply (div_eq_iff modulusPositive.ne').mpr
      ring

end Numerical

/-! ## Shared metric and conditioning arguments -/

namespace DrawLaws

variable {C : DrawSystem Ω G X} (laws : DrawLaws C)

include laws

theorem fixed_factor {α β : Type} {A : Ω → α} {T : Ω → β}
    {a : X} (fixed : C.Fixed A a) (determined : FactorsThrough A T) :
    C.Fixed T a := by
  intro g equality
  apply fixed g
  funext sample
  exact determined _ _ (congrFun equality sample)

theorem pull_factor {α β : Type} {A : Ω → α} {T : Ω → β}
    {g : G} (fixed : C.pull g T = T) (determined : FactorsThrough A T) :
    C.pull g A = A := by
  funext sample
  exact determined _ _ (congrFun fixed sample)

theorem independent_right {α β γ : Type}
    {A : Ω → α} {B : Ω → β} {T : Ω → γ}
    (independent : C.Independent A T) (determined : FactorsThrough B T) :
    C.Independent A B :=
  laws.independent_symm
    (laws.independent_factor (laws.independent_symm independent) determined)

theorem equivariant_fixed {α : Type} {f : (Ω → α) → X}
    (equivariant : C.Equivariant f) {A : Ω → α}
    (uniform : C.Uniform A) :
    C.Fixed A (f A) := by
  intro g equality
  rw [equivariant g A uniform, equality]

theorem scaled_equivariant {α : Type} (l : ℝ≥0) :
    C.Equivariant (fun A : Ω → α => C.scaledReference l A) := by
  intro g A uniform
  unfold DrawSystem.scaledReference
  rw [laws.act_scale, laws.reference_equivariant g (laws.local_uniform uniform)]

theorem scaled_fixed {α : Type} {A : Ω → α}
    (l : ℝ≥0) (localDraw : C.IsLocal A) :
    C.Fixed A (C.scaledReference l A) :=
  laws.fixed_scale l (laws.reference_fixed localDraw)

theorem scaled_simple {α : Type} {A : Ω → α}
    (l : ℝ≥0) (uniform : C.Uniform A) :
    C.Simple (C.scaledReference l A) :=
  laws.simple_scale l (laws.reference_simple uniform)

theorem box_distance_right (a b c : X) :
    dist (a ⊞₂ c) (b ⊞₂ c) ≤ dist a b := by
  simpa using laws.box_distance a c b c

theorem conditioned_transfer {α : Type} (T : Ω → α)
    (a b c : X) {firstError secondError : ℝ}
    (first : dist a b ≤ firstError) (second : dist b c ≤ secondError) :
    dist (C.condition T a) (C.condition T c) ≤
      firstError + secondError :=
  (laws.condition_distance T a c).trans
    ((dist_triangle a b c).trans (add_le_add first second))

theorem condition_invariant {α : Type} {T : Ω → α} {g : G}
    (fixed : C.pull g T = T) (a : X) :
    C.condition T (C.act g a) = C.condition T a := by
  have equality := laws.condition_equivariant g T a
  rw [fixed, laws.condition_fixed T a g fixed] at equality
  exact equality.symm

-- MIT Project 11 · P.M70643 · lines 40–43.
theorem distance_invariant {α β : Type} {T : Ω → α} {E : Ω → β}
    {f : (Ω → β) → X} {a : X} {g : G}
    (equivariant : C.Equivariant f) (uniform : C.Uniform E)
    (fixedPoint : C.Fixed T a) (fixedDraw : C.pull g T = T) :
    dist a (f E) = dist a (f (C.pull g E)) := by
  calc
    dist a (f E) = dist (C.act g a) (C.act g (f E)) :=
      (laws.act_distance g a (f E)).symm
    _ = dist a (f (C.pull g E)) := by
      rw [fixedPoint g fixedDraw, equivariant g E uniform]

-- MIT Project 11 · P.M12213 · lines 68–81.
-- MIT Project 11 · P.M94300 · lines 10–16.
theorem comparison_of_uniform_pair {k : ℕ} [NeZero k]
    {first second : (Ω → ZMod k) → X} {bound : ℝ}
    (firstEquivariant : C.Equivariant first)
    (secondEquivariant : C.Equivariant second)
    {A E : Ω → ZMod k} (uniform : C.Uniform (joint A E))
    (estimate : dist (first (addDraw A E) ⊞₂ second E)
      (first A ⊞₂ second E) ≤ bound) :
    C.Comparison first second bound := by
  intro B F targetUniform
  obtain ⟨g, equality⟩ := laws.uniform_transport uniform targetUniform
  obtain ⟨uniformA, uniformE, independent⟩ :=
    laws.uniform_components uniform
  have uniformSum :=
    (laws.uniform_shift uniformA independent (factors_refl E)).1
  have pullA : C.pull g A = B := by
    funext sample
    exact congrArg Prod.fst (congrFun equality sample)
  have pullE : C.pull g E = F := by
    funext sample
    exact congrArg Prod.snd (congrFun equality sample)
  have pullSum : C.pull g (addDraw A E) = addDraw B F := by
    change addDraw (C.pull g A) (C.pull g E) = _
    rw [pullA, pullE]
  have transported := laws.act_distance g
    (first (addDraw A E) ⊞₂ second E) (first A ⊞₂ second E)
  rw [laws.act_box, laws.act_box,
    firstEquivariant g _ uniformSum, firstEquivariant g _ uniformA,
    secondEquivariant g _ uniformE, pullSum, pullA, pullE] at transported
  exact transported.le.trans estimate

-- MIT Project 11 · P.M70643 · lines 12–27.
-- MIT Project 11 · P.M94300 · lines 72–83.
theorem small_disagreement {α : Type} [Fintype α]
    {p n : ℕ} {l : ℝ≥0} {J : ℝ} {f : (Ω → α) → X}
    {A B : Ω → α}
    (parameters : Parameters p n l J)
    (cardBound : Real.log (Fintype.card α) ≤ J)
    (equivariant : C.Equivariant f) (controlled : C.Controlled f l)
    (uniformA : C.Uniform A) (uniformB : C.Uniform B)
    (error : C.disagreement A B ≤ 2 * J⁻¹ ^ 3) :
    dist (f A) (f B) ≤ 1 := by
  obtain ⟨cubeNonnegative, doubleBound, -, -⟩ :=
    inverse_error_bounds parameters.large
  have distance := laws.entropy_distance equivariant controlled
    uniformA uniformB error doubleBound
  have errorNonnegative : 0 ≤ 2 * J⁻¹ ^ 3 :=
    mul_nonneg (by norm_num) cubeNonnegative
  have logarithmBound :
      2 * J⁻¹ ^ 3 * Real.log (Fintype.card α) ≤
        2 * J⁻¹ ^ 3 * J :=
    mul_le_mul_of_nonneg_left cardBound errorNonnegative
  have root :
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) +
        2 * J⁻¹ ^ 3 * Real.log (Fintype.card α)) ≤
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) +
        2 * J⁻¹ ^ 3 * J) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl logarithmBound
  exact distance.trans
    ((mul_le_mul_of_nonneg_left root
      (show 0 ≤ 4 * (l : ℝ) by positivity)).trans parameters.entropy)

-- MIT Project 11 · P.M70643 · lines 87–93.
-- MIT Project 11 · P.M12213 · lines 28–30.
-- MIT Project 11 · P.M94300 · lines 20–28.
theorem raw_fixed {Δ α : Type} {Q : ℕ}
    {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X} {l : ℝ≥0}
    {V : Ω → ℤ} {T : Ω → α}
    (baseFixed : C.Fixed Z a) (baseFactor : FactorsThrough Z T)
    (inputFactor : FactorsThrough V T) (localDraw : C.IsLocal T) :
    C.Fixed T (C.raw Z x a l V) := by
  have translated :=
    translate_factors (baseFactor.comp x) inputFactor
  exact laws.fixed_box (laws.fixed_factor baseFixed baseFactor)
    (laws.fixed_factor
      (laws.scaled_fixed l (laws.local_factor localDraw translated))
      translated)

-- MIT Project 11 · P.M94300 · lines 29–33.
theorem model_condition {Δ : Type} {Q k : ℕ} [NeZero k]
    {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X} {l : ℝ≥0}
    {Y : (Ω → ZMod k) → X} {E : Ω → ZMod k}
    (model : C.IsModel Z x a l Y)
    (uniform : C.Uniform E) (independent : C.Independent E Z) :
    Y E = C.condition E (C.raw Z x a l (representative E)) := by
  rw [model.independent E uniform independent]
  unfold DrawSystem.evaluation
  exact laws.condition_same (representative_factors E)
    (factors_representative E) (C.raw Z x a l (representative E))

-- MIT Project 11 · P.M12213 · lines 13–19.
theorem independent_reference_box {α β γ : Type}
    {D : Ω → α} {T : Ω → β} {V : Ω → γ}
    {a : X} (l : ℝ≥0)
    (uniform : C.Uniform D) (independent : C.Independent D T)
    (localDraw : C.IsLocal T) (determined : FactorsThrough V T)
    (fixed : C.Fixed T a) :
    C.scaledReference l D ⊞₂ (a ⊞₂ C.scaledReference l V) =
      a ⊞₂ C.scaledReference l (joint D V) := by
  have simple := laws.scaled_simple l uniform
  have fixedD := laws.scaled_fixed l (laws.local_uniform uniform)
  have fixedV := laws.fixed_factor
    (laws.scaled_fixed l (laws.local_factor localDraw determined)) determined
  rw [laws.reference_joint (laws.independent_right independent determined) l]
  rw [laws.box_comm a (C.scaledReference l V),
    laws.independent_assoc independent simple fixedD fixedV fixed]
  exact laws.box_comm _ _

-- MIT Project 11 · P.M12213 · lines 22–33.
theorem reference_model_condition {Δ : Type} {Q k : ℕ} [NeZero k]
    {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X} {l : ℝ≥0}
    {Y : (Ω → ZMod k) → X} {D E : Ω → ZMod k}
    (model : C.IsModel Z x a l Y)
    (baseLocal : C.IsLocal Z) (baseFixed : C.Fixed Z a)
    (uniform : C.Uniform (joint D E))
    (independent : C.Independent (joint D E) Z) :
    C.scaledReference l D ⊞₂ Y E =
      C.condition (joint D E)
        (a ⊞₂ C.scaledReference l
          (joint D (translate (x ∘ Z) (representative E)))) := by
  obtain ⟨uniformD, uniformE, independentDE⟩ :=
    laws.uniform_components uniform
  have independentD := laws.independent_split independentDE independent
  have independentD' : C.Independent D (joint Z E) :=
    laws.independent_right independentD
      ((factors_second E Z).joint (factors_first E Z))
  have independentE :=
    laws.independent_factor independent (factors_second D E)
  have localPair := laws.local_joint baseLocal (laws.local_uniform uniformE)
  have inputFactor :=
    (representative_factors E).trans (factors_second Z E)
  have translated :=
    translate_factors ((factors_first Z E).comp x) inputFactor
  have fixedRaw := laws.raw_fixed (l := l) (x := x) baseFixed
    (factors_first Z E) inputFactor localPair
  rw [laws.model_condition model uniformE independentE]
  rw [← laws.condition_box independentD' (factors_second Z E)
    (laws.scaled_simple l uniformD)
    (laws.scaled_fixed l (laws.local_uniform uniformD)) fixedRaw]
  unfold DrawSystem.raw
  rw [laws.independent_reference_box l uniformD independentD'
    localPair translated (laws.fixed_factor baseFixed (factors_first Z E))]

end DrawLaws

/-! ## Integer corrections -/

section Corrections

variable {p j : ℕ} [NeZero p] {m : ℝ}

-- MIT Project 11 · P.M70643 · lines 46–64.
open Classical in
/-- Correct an integer input only when its residue agrees with the draw. -/
def inputCorrection (k : ℕ) (entry : ZMod k × ℤ) : ℤ :=
  if entry.1 = (entry.2 : ZMod k) then
    entry.2 - (entry.1.val : ℤ)
  else 0

theorem input_correction_of_equal {k : ℕ}
    (E : Ω → ZMod k) (V : Ω → ℤ) (sample : Ω)
    (agreement : E sample = reduce k V sample) :
    inputCorrection k (joint E V sample) =
      V sample - representative E sample := by
  classical
  change E sample = (V sample : ZMod k) at agreement
  unfold inputCorrection joint representative
  dsimp only
  simp only [agreement, ite_true]

theorem input_correction_bounds
    (residueBound : 2 * (p : ℝ) ^ j ≤ m)
    (E : Ω → ZMod (p ^ j)) (V : Ω → ℤ)
    (inputBound : ∀ sample, |(V sample : ℝ)| ≤ m / 2)
    (sample : Ω) :
    |(inputCorrection (p ^ j) (joint E V sample) : ℝ)| ≤ m ∧
      (p : ℤ) ^ j ∣ inputCorrection (p ^ j) (joint E V sample) := by
  classical
  have residueUpper : ((E sample).val : ℝ) ≤ (p : ℝ) ^ j := by
    exact_mod_cast (ZMod.val_lt (E sample)).le
  have residueLower : (0 : ℝ) ≤ (E sample).val := Nat.cast_nonneg _
  have modulusNonnegative : 0 ≤ (p : ℝ) ^ j := by positivity
  have mNonnegative : 0 ≤ m := by
    nlinarith only [residueBound, modulusNonnegative]
  by_cases agreement : E sample = reduce (p ^ j) V sample
  · rw [input_correction_of_equal E V sample agreement]
    constructor
    · have bound := abs_le.mp (inputBound sample)
      unfold representative
      push_cast
      rw [abs_le]
      constructor <;>
        linarith only [bound.1, bound.2, residueBound, residueUpper,
          residueLower, mNonnegative]
    · have zero :
          ((V sample - representative E sample : ℤ) :
            ZMod (p ^ j)) = 0 := by
        rw [Int.cast_sub]
        have castRepresentative :
            (representative E sample : ZMod (p ^ j)) = E sample := by
          simp [representative]
        rw [castRepresentative, agreement]
        simp [reduce]
      have divides :
          ((p ^ j : ℕ) : ℤ) ∣ V sample - representative E sample :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).mp zero
      simpa only [Nat.cast_pow] using divides
  · have zero : inputCorrection (p ^ j) (joint E V sample) = 0 := by
      change E sample ≠ (V sample : ZMod (p ^ j)) at agreement
      unfold inputCorrection joint
      simp only [agreement, ite_false]
    rw [zero]
    exact ⟨by simpa only [Int.cast_zero, abs_zero] using mNonnegative,
      dvd_zero _⟩

-- MIT Project 11 · P.M12213 · lines 82–98.
/-- The integer carry discarded by modular addition. -/
def modularCarry (k : ℕ) (entry : ZMod k × ZMod k) : ℤ :=
  (entry.1.val : ℤ) + (entry.2.val : ℤ) -
    ((entry.2 + entry.1).val : ℤ)

theorem modular_carry_bounds
    (residueBound : 2 * (p : ℝ) ^ j ≤ m)
    (D E : Ω → ZMod (p ^ j)) (sample : Ω) :
    |(modularCarry (p ^ j) (joint D E sample) : ℝ)| ≤ m ∧
      (p : ℤ) ^ j ∣ modularCarry (p ^ j) (joint D E sample) := by
  constructor
  · have firstUpper : ((D sample).val : ℝ) ≤ (p : ℝ) ^ j := by
      exact_mod_cast (ZMod.val_lt (D sample)).le
    have secondUpper : ((E sample).val : ℝ) ≤ (p : ℝ) ^ j := by
      exact_mod_cast (ZMod.val_lt (E sample)).le
    have sumUpper :
        ((E sample + D sample).val : ℝ) ≤ (p : ℝ) ^ j := by
      exact_mod_cast (ZMod.val_lt (E sample + D sample)).le
    have firstLower : (0 : ℝ) ≤ (D sample).val := Nat.cast_nonneg _
    have secondLower : (0 : ℝ) ≤ (E sample).val := Nat.cast_nonneg _
    have sumLower : (0 : ℝ) ≤ (E sample + D sample).val := Nat.cast_nonneg _
    simp only [modularCarry, joint]
    push_cast
    rw [abs_le]
    constructor <;>
      linarith only [residueBound, firstUpper, secondUpper, sumUpper,
        firstLower, secondLower, sumLower]
  · have zero :
        (modularCarry (p ^ j) (joint D E sample) : ZMod (p ^ j)) = 0 := by
      simp only [modularCarry, joint, Int.cast_sub, Int.cast_add,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
    have divides :
        ((p ^ j : ℕ) : ℤ) ∣ modularCarry (p ^ j) (joint D E sample) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).mp zero
    simpa only [Nat.cast_pow] using divides

end Corrections

/-! ## Independent evaluation -/

section IndependentEvaluation

variable {C : DrawSystem Ω G X} {Δ : Type}
variable {p n j Q : ℕ} [Fact p.Prime] [NeZero p] [NeZero Q]
variable {l : ℝ≥0} {m d J : ℝ}
variable {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X}
variable {Y : (Ω → ZMod (p ^ j)) → X}

-- MIT Project 11 · P.M70643 · lines 31–98.
/-- Evaluate an approximately matching modular input.

The correction fails with probability at most `J⁻¹ ^ 3`.
The original residue disagreement costs at most `J⁻¹ ^ 4`.
The entropy estimate absorbs their sum at distance cost `1`.
The motion of the base point contributes `d`.
-/
theorem evaluate_independent_input
    (laws : DrawLaws C)
    (replacement : IndependentReplacement C (p ^ j) Z)
    (parameters : Parameters p n l J)
    (setup : Setup C p j Z x a m J)
    (model : C.IsModel Z x a l Y)
    (correction : CorrectionProperty C p j Z x a m d J)
    (V : Ω → ℤ) (localInput : C.IsLocal V)
    (independentInput : C.Independent V Z)
    (inputBound : ∀ sample, |(V sample : ℝ)| ≤ m / 2)
    (E : Ω → ZMod (p ^ j)) (uniformE : C.Uniform E)
    (matching : C.disagreement E (reduce (p ^ j) V) ≤ J⁻¹ ^ 4) :
    dist (C.evaluation Z x a l V) (Y E) ≤ d + 1 := by
  -- P.M70643, lines 33–45.
  obtain ⟨g, fixedV, independentPair⟩ :=
    replacement V E localInput independentInput (laws.local_uniform uniformE)
  let B := C.pull g E
  have uniformB : C.Uniform B := laws.uniform_pull g uniformE
  have matchingB : C.disagreement B (reduce (p ^ j) V) ≤ J⁻¹ ^ 4 := by
    have pullReduction :
        C.pull g (reduce (p ^ j) V) = reduce (p ^ j) V := by
      change reduce (p ^ j) (C.pull g V) = _
      rw [fixedV]
    have equality :
        C.disagreement B (reduce (p ^ j) V) =
          C.disagreement E (reduce (p ^ j) V) := by
      calc
        _ = C.disagreement (C.pull g E)
            (C.pull g (reduce (p ^ j) V)) := by rw [pullReduction]
        _ = _ := laws.probability_pull g
          (fun sample => E sample ≠ reduce (p ^ j) V sample)
    exact equality.le.trans matching
  have baseInvariant : C.Fixed V (C.evaluation Z x a l V) :=
    laws.condition_fixed V _
  rw [laws.distance_invariant model.equivariant uniformE baseInvariant fixedV]
  change dist _ (Y B) ≤ _
  have independentB : C.Independent B Z :=
    laws.independent_factor independentPair (factors_first B V)
  rw [laws.model_condition model uniformB independentB]

  -- P.M70643, lines 46–64.
  let T := joint B V
  let S := inputCorrection (p ^ j)
  have independentT : C.Independent T Z := independentPair
  obtain ⟨h, ⟨fixedT, shiftError⟩, baseError⟩ :=
    correction T S independentT
      (input_correction_bounds setup.size.residue_bound B V inputBound)

  -- P.M70643, lines 65–71.
  have fixedB : C.pull h B = B :=
    laws.pull_factor fixedT (factors_first B V)
  have independentX : C.Independent (x ∘ Z) T :=
    laws.independent_factor (laws.independent_symm independentT)
      ((factors_refl Z).comp x)
  have representativeFactor : FactorsThrough (representative B) T :=
    (representative_factors B).trans (factors_first B V)
  have uniformFirst :=
    (laws.uniform_translate setup.uniform independentX representativeFactor).1
  have uniformSecond :=
    (laws.uniform_translate setup.uniform independentX (factors_second B V)).1
  have pullTranslated :
      C.pull h (translate (x ∘ Z) (representative B)) =
        translate (C.pull h (x ∘ Z)) (representative B) := by
    change translate (C.pull h (x ∘ Z)) (representative (C.pull h B)) = _
    rw [fixedB]

  -- P.M70643, lines 72–82.
  have combinedError :
      C.disagreement
        (translate (C.pull h (x ∘ Z)) (representative B))
        (translate (x ∘ Z) V) ≤ 2 * J⁻¹ ^ 3 := by
    have fourth := (inverse_error_bounds parameters.large).2.2.1
    have unionBound :
        C.disagreement
            (translate (C.pull h (x ∘ Z)) (representative B))
            (translate (x ∘ Z) V) ≤
          C.disagreement (C.pull h (x ∘ Z))
            (translate (x ∘ Z) (S ∘ T)) +
          C.disagreement B (reduce (p ^ j) V) := by
      apply laws.probability_union
      intro sample noShiftError noResidueError
      have shiftEquality :
          C.pull h (x ∘ Z) sample =
            translate (x ∘ Z) (S ∘ T) sample :=
        not_ne_iff.mp noShiftError
      have residueEquality :
          B sample = reduce (p ^ j) V sample :=
        not_ne_iff.mp noResidueError
      have corrected :
          S (T sample) = V sample - representative B sample :=
        input_correction_of_equal B V sample residueEquality
      apply not_ne_iff.mpr
      change C.pull h (x ∘ Z) sample +
          (representative B sample : ZMod Q) =
        (x ∘ Z) sample + (V sample : ZMod Q)
      change C.pull h (x ∘ Z) sample =
        (x ∘ Z) sample + (S (T sample) : ZMod Q) at shiftEquality
      rw [shiftEquality, corrected, Int.cast_sub]
      ring
    calc
      _ ≤ J⁻¹ ^ 3 + J⁻¹ ^ 4 :=
        unionBound.trans (add_le_add shiftError matchingB)
      _ ≤ J⁻¹ ^ 3 + J⁻¹ ^ 3 := add_le_add le_rfl fourth
      _ = 2 * J⁻¹ ^ 3 := by ring

  -- P.M70643, lines 83–86.
  have uniformMoved := laws.uniform_pull h uniformFirst
  rw [pullTranslated] at uniformMoved
  have modularLog : Real.log (Fintype.card (ZMod Q)) ≤ J := by
    rw [ZMod.card]
    exact setup.size.log_bound
  have referenceError := laws.small_disagreement parameters modularLog
    (laws.scaled_equivariant l) (laws.reference_controlled l)
    uniformMoved uniformSecond combinedError
  have rawError :
      dist (C.act h (C.raw Z x a l (representative B)))
        (C.raw Z x a l V) ≤ d + 1 := by
    unfold DrawSystem.raw
    rw [laws.act_box, laws.scaled_equivariant l h _ uniformFirst,
      pullTranslated]
    exact (laws.box_distance _ _ _ _).trans
      (add_le_add baseError referenceError)

  -- P.M70643, lines 87–98.
  have fixedFirst : C.Fixed (joint Z B)
      (C.raw Z x a l (representative B)) :=
    laws.raw_fixed setup.fixed (factors_first Z B)
      ((representative_factors B).trans (factors_second Z B))
      (laws.local_joint setup.localDraw (laws.local_uniform uniformB))
  have fixedSecond : C.Fixed (joint Z V) (C.raw Z x a l V) :=
    laws.raw_fixed setup.fixed (factors_first Z V) (factors_second Z V)
      (laws.local_joint setup.localDraw localInput)
  have firstProjection := laws.condition_independent
    (laws.independent_symm independentT) (factors_first B V) fixedFirst
  have secondProjection := laws.condition_independent
    (laws.independent_symm independentT) (factors_second B V) fixedSecond
  unfold DrawSystem.evaluation
  rw [← firstProjection, ← secondProjection, dist_comm]
  rw [← laws.condition_invariant fixedT
    (C.raw Z x a l (representative B))]
  exact (laws.condition_distance T
    (C.act h (C.raw Z x a l (representative B)))
    (C.raw Z x a l V)).trans rawError

end IndependentEvaluation

/-! ## Comparison of the model with the reference -/

section ReferenceComparison

variable {C : DrawSystem Ω G X} {Δ : Type}
variable {p n j Q : ℕ} [Fact p.Prime] [NeZero p] [NeZero Q]
variable {l : ℝ≥0} {m d J : ℝ}
variable {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X}
variable {Y : (Ω → ZMod (p ^ j)) → X}

-- MIT Project 11 · P.M12213 · lines 65–139.
/-- Compare a model with the scaled reference.

The modular carry is at most `m` in absolute value. Its correction
costs `d`. The entropy estimate on the product alphabet costs `1`.
-/
theorem compare_model_to_reference
    (laws : DrawLaws C)
    (parameters : Parameters p n l J) (index : j ≤ n)
    (setup : Setup C p j Z x a m J)
    (model : C.IsModel Z x a l Y)
    (correction : CorrectionProperty C p j Z x a m d J) :
    C.Comparison Y
      (fun D : Ω → ZMod (p ^ j) => C.scaledReference l D) (d + 1) := by
  -- P.M12213, lines 68–78.
  obtain ⟨E, uniformE, independentE⟩ :=
    laws.fresh (ZMod (p ^ j)) setup.localDraw
  obtain ⟨D, uniformD, independentD⟩ :=
    laws.fresh (ZMod (p ^ j))
      (laws.local_joint (laws.local_uniform uniformE) setup.localDraw)
  have independentDE :=
    laws.independent_right independentD (factors_first E Z)
  have independentPair := laws.independent_pair independentD independentE
  let T := joint D E
  let B := addDraw E D
  have factorB : FactorsThrough B T :=
    addDraw_factors (factors_second D E) (factors_first D E)
  obtain ⟨uniformB, independentBD⟩ :=
    laws.uniform_shift uniformE (laws.independent_symm independentDE)
      (factors_refl D)
  have recoverPair : FactorsThrough T (joint D B) := by
    intro sample other equality
    have first : D sample = D other := congrArg Prod.fst equality
    have sum : E sample + D sample = E other + D other :=
      congrArg Prod.snd equality
    rw [first] at sum
    exact Prod.ext first (add_right_cancel sum)
  have forwardPair : FactorsThrough (joint D B) T :=
    (factors_first D E).joint factorB
  have independentShifted : C.Independent (joint D B) Z :=
    laws.independent_factor independentPair forwardPair
  have uniformPair := laws.uniform_joint uniformD uniformE independentDE
  have uniformShifted : C.Uniform (joint D B) :=
    laws.uniform_joint uniformD uniformB
      (laws.independent_symm independentBD)

  -- P.M12213, lines 79–81.
  apply laws.comparison_of_uniform_pair model.equivariant
    (laws.scaled_equivariant l)
    (laws.uniform_joint uniformE uniformD (laws.independent_symm independentDE))
  change dist (Y B ⊞₂ C.scaledReference l D)
    (Y E ⊞₂ C.scaledReference l D) ≤ _
  rw [laws.box_comm (Y B), laws.box_comm (Y E),
    laws.reference_model_condition model setup.localDraw setup.fixed
      uniformShifted independentShifted,
    laws.reference_model_condition model setup.localDraw setup.fixed
      uniformPair independentPair,
    laws.condition_same forwardPair recoverPair]

  -- P.M12213, lines 82–106.
  let S := modularCarry (p ^ j)
  obtain ⟨g, ⟨fixedT, shiftError⟩, baseError⟩ :=
    correction T S independentPair
      (modular_carry_bounds setup.size.residue_bound D E)
  have fixedD : C.pull g D = D :=
    laws.pull_factor fixedT (factors_first D E)
  have fixedB : C.pull g B = B := laws.pull_factor fixedT factorB
  let U := joint D (translate (x ∘ Z) (representative B))
  let R := joint D (translate (x ∘ Z) (representative E))
  let R' := joint D
    (translate (translate (x ∘ Z) (representative E)) (representative D))
  have independentX : C.Independent (x ∘ Z) T :=
    laws.independent_factor (laws.independent_symm independentPair)
      ((factors_refl Z).comp x)

  -- P.M12213, lines 107–119.
  have pullU :
      C.pull g U =
        joint D (translate (C.pull g (x ∘ Z)) (representative B)) := by
    change joint (C.pull g D)
      (translate (C.pull g (x ∘ Z)) (representative (C.pull g B))) = _
    rw [fixedD, fixedB]
  obtain ⟨uniformFirst, independentFirst⟩ :=
    laws.uniform_translate setup.uniform independentX
      ((representative_factors B).trans factorB)
  obtain ⟨uniformSecond, independentSecond⟩ :=
    laws.uniform_translate setup.uniform independentX
      ((representative_factors E).trans (factors_second D E))
  obtain ⟨uniformThird, independentThird⟩ :=
    laws.uniform_translate uniformSecond independentSecond
      ((representative_factors D).trans (factors_first D E))
  have uniformU : C.Uniform U :=
    laws.uniform_joint uniformD uniformFirst
      (laws.independent_symm
        (laws.independent_right independentFirst (factors_first D E)))
  have uniformMoved := laws.uniform_pull g uniformU
  have uniformTarget : C.Uniform R' :=
    laws.uniform_joint uniformD uniformThird
      (laws.independent_symm
        (laws.independent_right independentThird (factors_first D E)))

  -- P.M12213, lines 120–125.
  have referenceEquality : C.reference R = C.reference R' := by
    apply laws.reference_same
    · intro sample other equality
      have first : D sample = D other := congrArg Prod.fst equality
      have second :
          translate (x ∘ Z) (representative E) sample +
              (representative D sample : ZMod Q) =
            translate (x ∘ Z) (representative E) other +
              (representative D other : ZMod Q) :=
        congrArg Prod.snd equality
      have sameRepresentative :=
        representative_factors D sample other first
      rw [sameRepresentative] at second
      exact Prod.ext first (add_right_cancel second)
    · intro sample other equality
      have first : D sample = D other := congrArg Prod.fst equality
      have second :
          translate (x ∘ Z) (representative E) sample =
            translate (x ∘ Z) (representative E) other :=
        congrArg Prod.snd equality
      refine Prod.ext first ?_
      change translate (x ∘ Z) (representative E) sample +
          (representative D sample : ZMod Q) =
        translate (x ∘ Z) (representative E) other +
          (representative D other : ZMod Q)
      rw [second, representative_factors D sample other first]

  -- P.M12213, lines 126–135.
  have disagreement : C.disagreement (C.pull g U) R' ≤ J⁻¹ ^ 3 := by
    rw [pullU]
    refine le_trans ?_ shiftError
    apply laws.probability_mono
    intro sample different
    intro equality
    apply different
    refine Prod.ext rfl ?_
    change C.pull g (x ∘ Z) sample + (representative B sample : ZMod Q) =
      (x ∘ Z) sample + (representative E sample : ZMod Q) +
        (representative D sample : ZMod Q)
    change C.pull g (x ∘ Z) sample =
      (x ∘ Z) sample + (S (T sample) : ZMod Q) at equality
    rw [equality]
    simp only [S, T, modularCarry, joint, B, addDraw, representative]
    push_cast
    ring

  -- P.M12213, lines 136–139.
  obtain ⟨errorBound, entropyBound⟩ :=
    product_entropy_bound parameters index setup.size.log_bound
  have referenceError :
      dist (C.scaledReference l (C.pull g U))
        (C.scaledReference l R') ≤ 1 :=
    (laws.entropy_distance
      (f := fun A : Ω → ZMod (p ^ j) × ZMod Q =>
        C.scaledReference l A)
      (laws.scaled_equivariant l)
      (laws.reference_controlled l) uniformMoved uniformTarget
      disagreement errorBound).trans entropyBound
  have scaledEquality :
      C.scaledReference l R = C.scaledReference l R' := by
    unfold DrawSystem.scaledReference
    rw [referenceEquality]
  change dist (C.condition T (a ⊞₂ C.scaledReference l U))
    (C.condition T (a ⊞₂ C.scaledReference l R)) ≤ d + 1
  rw [← laws.condition_invariant fixedT (a ⊞₂ C.scaledReference l U)]
  refine (laws.condition_distance T
    (C.act g (a ⊞₂ C.scaledReference l U))
    (a ⊞₂ C.scaledReference l R)).trans ?_
  rw [laws.act_box, laws.scaled_equivariant l g U uniformU, scaledEquality]
  exact (laws.box_distance (C.act g a)
    (C.scaledReference l (C.pull g U)) a
    (C.scaledReference l R')).trans
      (add_le_add baseError referenceError)

end ReferenceComparison

/-! ## Comparison of an approximation with the model -/

section ApproximationComparison

variable {C : DrawSystem Ω G X} {Δ : Type}
variable {p n j Q : ℕ} [Fact p.Prime] [NeZero p] [NeZero Q]
variable {l : ℝ≥0} {m d J : ℝ}
variable {Z : Ω → Δ} {x : Δ → ZMod Q} {a : X}
variable {Y r : (Ω → ZMod (p ^ j)) → X}

-- MIT Project 11 · P.M94300 · lines 8–106.
/-- Compare an approximation with a conditioned model.

The wrap event contributes at most `2 * J⁻¹ ^ 3` in probability
and at most `1` in distance. The independent translation estimate
contributes `d`. Conditioning preserves their sum.
-/
theorem compare_approximation_to_model
    (laws : DrawLaws C)
    (parameters : Parameters p n l J) (index : j ≤ n)
    (setup : Setup C p j Z x a m J)
    (model : C.IsModel Z x a l Y)
    (approximation : C.IsApproximation r)
    (controlled : C.Controlled r l)
    (translationBound :
      ∀ D : Ω → ZMod (p ^ j), C.Uniform D → C.Independent D Z →
        dist (r (addDraw D (changeModulus (p ^ j) ∘ x ∘ Z)) ⊞₂ a)
          (r D ⊞₂ a) ≤ d) :
    C.Comparison r Y (d + 1) := by
  -- P.M94300, lines 10–19.
  obtain ⟨P, uniformP, independentP⟩ :=
    laws.fresh (ZMod (p ^ j) × ZMod (p ^ j)) setup.localDraw
  let A : Ω → ZMod (p ^ j) := fun sample => (P sample).1
  let E : Ω → ZMod (p ^ j) := fun sample => (P sample).2
  have uniformPair : C.Uniform (joint A E) := uniformP
  have independentPair : C.Independent (joint A E) Z := independentP
  apply laws.comparison_of_uniform_pair approximation.equivariant
    model.equivariant uniformPair
  obtain ⟨uniformA, uniformE, independentAE⟩ :=
    laws.uniform_components uniformPair
  have independentA := laws.independent_split independentAE independentPair
  let T := joint E Z
  have factorE : FactorsThrough E T := factors_first E Z
  have factorZ : FactorsThrough Z T := factors_second E Z

  -- P.M94300, lines 20–33.
  let base := x ∘ Z
  let B := translate base (representative E)
  let F := C.scaledReference l B
  have factorB : FactorsThrough B T :=
    translate_factors (factorZ.comp x)
      ((representative_factors E).trans factorE)
  have fixedBase : C.Fixed T a := laws.fixed_factor setup.fixed factorZ
  have localT : C.IsLocal T :=
    laws.local_joint (laws.local_uniform uniformE) setup.localDraw
  have fixedF : C.Fixed T F :=
    laws.fixed_factor
      (laws.scaled_fixed l (laws.local_factor localT factorB)) factorB
  have fixedRaw : C.Fixed T (a ⊞₂ F) := laws.fixed_box fixedBase fixedF
  have independentE : C.Independent E Z :=
    laws.independent_factor independentPair (factors_second A E)
  have modelEquality : Y E = C.condition E (a ⊞₂ F) :=
    laws.model_condition model uniformE independentE

  -- P.M94300, lines 34–37.
  have projection :
      ∀ S : Ω → ZMod (p ^ j), C.Uniform S → C.Independent S T →
        C.condition (joint S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := by
    intro S uniformS independentS
    rw [modelEquality]
    exact laws.condition_box
      (A := S) (T := T) (E := E)
      (a := r S) (b := a ⊞₂ F)
      independentS factorE
      (approximation.simple S uniformS)
      (laws.equivariant_fixed (f := r) (A := S)
        approximation.equivariant uniformS)
      fixedRaw

  -- P.M94300, lines 38–54.
  obtain ⟨uniformSum, independentSum⟩ :=
    laws.uniform_shift (A := A) (T := T) (B := E)
      uniformA independentA factorE
  let κ : ZMod Q → ZMod (p ^ j) := changeModulus (Q := Q) (p ^ j)
  let residue := κ ∘ base
  let negative : Ω → ZMod (p ^ j) := fun sample => -residue sample
  let D := addDraw A negative
  have factorNegative : FactorsThrough negative T := by
    intro sample other equality
    have sameBase := factorZ sample other equality
    simp [negative, residue, base, sameBase]
  have drawD : C.Uniform D ∧ C.Independent D T :=
    laws.uniform_shift (A := A) (T := T) (B := negative)
      uniformA independentA factorNegative
  have uniformD : C.Uniform D := drawD.1
  have independentD : C.Independent D T := drawD.2
  let shifted := addDraw D (κ ∘ B)
  have drawShifted : C.Uniform shifted ∧ C.Independent shifted T :=
    laws.uniform_shift (A := D) (T := T) (B := κ ∘ B)
      uniformD independentD (factorB.comp κ)
  have uniformShifted : C.Uniform shifted := drawShifted.1
  have independentShifted : C.Independent shifted T := drawShifted.2

  -- P.M94300, lines 55–71.
  have wrap :
      C.disagreement (addDraw A E) shifted ≤ 2 * J⁻¹ ^ 3 := by
    have agreement :
        ∀ sample, representative B sample =
          representative base sample + representative E sample →
          addDraw A E sample = shifted sample := by
      intro sample equality
      have reduced := congrArg (Int.cast : ℤ → ZMod (p ^ j)) equality
      simp only [representative, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val] at reduced
      change A sample + E sample =
        A sample + -(κ (base sample)) + κ (B sample)
      change κ (B sample) = κ (base sample) + E sample at reduced
      rw [reduced]
      ring
    have independentBase : C.Independent base (representative E) :=
      laws.independent_right
        (laws.independent_factor (laws.independent_symm independentPair)
          ((factors_refl Z).comp x))
        ((representative_factors E).trans (factors_second A E))
    have inputSize : ∀ sample, |(representative E sample : ℝ)| ≤ m := by
      intro sample
      have upper : ((E sample).val : ℝ) ≤ (p : ℝ) ^ j := by
        exact_mod_cast (ZMod.val_lt (E sample)).le
      have nonnegative : (0 : ℝ) ≤ (E sample).val := Nat.cast_nonneg _
      have modulusNonnegative : 0 ≤ (p : ℝ) ^ j := by positivity
      simp only [representative, Int.cast_natCast, abs_of_nonneg nonnegative]
      exact upper.trans (by
        nlinarith only [setup.size.residue_bound, modulusNonnegative])
    have wrapProbability :=
      laws.wrap_probability (A := base) (V := representative E)
        (m := m) setup.uniform independentBase inputSize
    have inclusion :
        C.disagreement (addDraw A E) shifted ≤
          C.probability (fun sample =>
            representative B sample ≠
              representative base sample + representative E sample) := by
      apply laws.probability_mono
      intro sample different equality
      exact different (agreement sample equality)
    exact inclusion.trans
      (wrapProbability.trans (wrap_error_bound parameters setup.size))

  -- P.M94300, lines 72–83.
  have firstError :
      dist (r (addDraw A E)) (r shifted) ≤ 1 :=
    laws.small_disagreement
      (A := addDraw A E) (B := shifted) (f := r)
      parameters (log_residue_card parameters index)
      approximation.equivariant controlled uniformSum uniformShifted wrap

  -- P.M94300, lines 84–91.
  have simpleD : C.Simple (r D) :=
    approximation.simple D uniformD
  have fixedD : C.Fixed D (r D) :=
    laws.equivariant_fixed (f := r) (A := D)
      approximation.equivariant uniformD
  have independentDB : C.Independent D B :=
    laws.independent_right (A := D) (B := B) (T := T)
      independentD factorB
  have simpleShifted : C.Simple (r shifted) :=
    approximation.simple shifted uniformShifted
  have fixedShifted : C.Fixed shifted (r shifted) :=
    laws.equivariant_fixed (f := r) (A := shifted)
      approximation.equivariant uniformShifted
  have rearrange :
      r shifted ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc
      r shifted ⊞₂ (a ⊞₂ F) =
          r shifted ⊞₂ (F ⊞₂ a) := by rw [laws.box_comm a F]
      _ = (r shifted ⊞₂ F) ⊞₂ a :=
        laws.independent_assoc
          (A := shifted) (T := T)
          (a := r shifted) (b := F) (c := a)
          independentShifted simpleShifted fixedShifted fixedF fixedBase
      _ = (r D ⊞₂ F) ⊞₂ a := by
        have absorbed : r shifted ⊞₂ F = r D ⊞₂ F :=
          laws.absorb_shift
            (k := p ^ j) (Q := Q)
            (D := D) (B := B) (r := r) (l := l)
            approximation.equivariant controlled uniformD independentDB κ
        exact congrArg (fun point : X => point ⊞₂ a) absorbed
      _ = r D ⊞₂ (F ⊞₂ a) :=
        (laws.independent_assoc
          (A := D) (T := T)
          (a := r D) (b := F) (c := a)
          independentD simpleD fixedD fixedF fixedBase).symm
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [laws.box_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F :=
        laws.independent_assoc
          (A := D) (T := T)
          (a := r D) (b := a) (c := F)
          independentD simpleD fixedD fixedBase fixedF

  -- P.M94300, lines 92–99.
  have secondError :
      dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    have assocA :
        r A ⊞₂ (a ⊞₂ F) = (r A ⊞₂ a) ⊞₂ F :=
      laws.independent_assoc
        (A := A) (T := T)
        (a := r A) (b := a) (c := F)
        independentA
        (approximation.simple A uniformA)
        (laws.equivariant_fixed (f := r) (A := A)
          approximation.equivariant uniformA)
        fixedBase fixedF
    rw [assocA]
    have recover : addDraw D (changeModulus (p ^ j) ∘ x ∘ Z) = A := by
      funext sample
      change A sample + -(κ (base sample)) + κ (base sample) = A sample
      simp
    have independentDZ : C.Independent D Z :=
      laws.independent_right (A := D) (B := Z) (T := T)
        independentD factorZ
    have estimate := translationBound D uniformD independentDZ
    rw [recover] at estimate
    have reverseEstimate : dist (r D ⊞₂ a) (r A ⊞₂ a) ≤ d := by
      rw [dist_comm]
      exact estimate
    calc
      dist ((r D ⊞₂ a) ⊞₂ F) ((r A ⊞₂ a) ⊞₂ F) ≤
          dist (r D ⊞₂ a) (r A ⊞₂ a) :=
        laws.box_distance_right (r D ⊞₂ a) (r A ⊞₂ a) F
      _ ≤ d := reverseEstimate

  -- P.M94300, lines 100–106.
  have sumFactor : FactorsThrough (joint (addDraw A E) E) (joint A E) :=
    (addDraw_factors (factors_first A E) (factors_second A E)).joint
      (factors_second A E)
  have recoverFactor : FactorsThrough (joint A E) (joint (addDraw A E) E) := by
    intro sample other equality
    dsimp only [joint, addDraw] at equality ⊢
    rcases Prod.mk.inj equality with ⟨sameSum, sameE⟩
    rw [sameE] at sameSum
    exact Prod.ext (add_right_cancel sameSum) sameE
  have firstBoxError :
      dist (r (addDraw A E) ⊞₂ (a ⊞₂ F))
        (r shifted ⊞₂ (a ⊞₂ F)) ≤ 1 := by
    calc
      dist (r (addDraw A E) ⊞₂ (a ⊞₂ F))
          (r shifted ⊞₂ (a ⊞₂ F)) ≤
          dist (r (addDraw A E)) (r shifted) :=
        laws.box_distance_right
          (r (addDraw A E)) (r shifted) (a ⊞₂ F)
      _ ≤ 1 := firstError
  have secondBoxError :
      dist (r shifted ⊞₂ (a ⊞₂ F)) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [rearrange]
    exact secondError
  have projectedSum :
      C.condition (joint A E) (r (addDraw A E) ⊞₂ (a ⊞₂ F)) =
        r (addDraw A E) ⊞₂ Y E := by
    calc
      C.condition (joint A E) (r (addDraw A E) ⊞₂ (a ⊞₂ F)) =
          C.condition (joint (addDraw A E) E)
            (r (addDraw A E) ⊞₂ (a ⊞₂ F)) :=
        laws.condition_same
          (A := joint A E) (B := joint (addDraw A E) E)
          recoverFactor sumFactor (r (addDraw A E) ⊞₂ (a ⊞₂ F))
      _ = r (addDraw A E) ⊞₂ Y E :=
        projection (addDraw A E) uniformSum independentSum
  have projectedA :
      C.condition (joint A E) (r A ⊞₂ (a ⊞₂ F)) = r A ⊞₂ Y E :=
    projection A uniformA independentA
  have transfer :
      dist
        (C.condition (joint A E) (r (addDraw A E) ⊞₂ (a ⊞₂ F)))
        (C.condition (joint A E) (r A ⊞₂ (a ⊞₂ F))) ≤ 1 + d := by
    calc
      dist
          (C.condition (joint A E) (r (addDraw A E) ⊞₂ (a ⊞₂ F)))
          (C.condition (joint A E) (r A ⊞₂ (a ⊞₂ F))) ≤
          dist (r (addDraw A E) ⊞₂ (a ⊞₂ F))
            (r A ⊞₂ (a ⊞₂ F)) :=
        laws.condition_distance (joint A E)
          (r (addDraw A E) ⊞₂ (a ⊞₂ F))
          (r A ⊞₂ (a ⊞₂ F))
      _ ≤ dist (r (addDraw A E) ⊞₂ (a ⊞₂ F))
            (r shifted ⊞₂ (a ⊞₂ F)) +
          dist (r shifted ⊞₂ (a ⊞₂ F))
            (r A ⊞₂ (a ⊞₂ F)) :=
        dist_triangle
          (r (addDraw A E) ⊞₂ (a ⊞₂ F))
          (r shifted ⊞₂ (a ⊞₂ F))
          (r A ⊞₂ (a ⊞₂ F))
      _ ≤ 1 + d := add_le_add firstBoxError secondBoxError
  rw [projectedSum, projectedA] at transfer
  calc
    dist (r (addDraw A E) ⊞₂ Y E) (r A ⊞₂ Y E) ≤ 1 + d := transfer
    _ = d + 1 := by ring

end ApproximationComparison

end ModelComparison

export ModelComparison
  (evaluate_independent_input compare_model_to_reference
    compare_approximation_to_model)

end RationalAbcReading.Lifts

end
