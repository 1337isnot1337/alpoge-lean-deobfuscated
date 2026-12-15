import RationalAbc.Lifts.MetricCone
import Mathlib.Data.Nat.Prime.Basic
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial box comparison

Reading edition of MIT Project 11, `P.M01995`.

* Lines 16–22 establish coordinate locality.
* Lines 24–36 establish strict decay of the moduli.
* Lines 39–174 propagate a translation through successive boxes.
* Lines 176–259 conjugate the translation and bound its displacement.
* Lines 261–271 bound the radial normalization.
* Lines 273–317 separate one coordinate by projection and construct
  the translated independent sample.

The probability and projection interfaces below state the geometric
and probabilistic inputs separately from the box induction, with the final
comparison framed against explicit aggregate displacement and projection
hypotheses.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.InitialBox

abbrev CoordinateName := ℕ × ℕ

abbrev Sample := (j : CoordinateName) → ZMod j.1

abbrev ObservationSpace (I : Finset CoordinateName) :=
  (j : {j // j ∈ I}) → ZMod j.1.1

def observe (I : Finset CoordinateName) (ω : Sample) :
    ObservationSpace I :=
  fun j => ω j.1

def coordinate (q l : ℕ) (ω : Sample) : ZMod q :=
  ω (q, l)

def Depends {A B : Type} (X : Sample → A) (Y : Sample → B) : Prop :=
  ∀ ω ω', Y ω = Y ω' → X ω = X ω'

theorem Depends.trans {A B C : Type}
    {X : Sample → A} {Y : Sample → B} {Z : Sample → C}
    (hXY : Depends X Y) (hYZ : Depends Y Z) :
    Depends X Z :=
  fun ω ω' h => hXY ω ω' (hYZ ω ω' h)

theorem Depends.refl {A : Type} (X : Sample → A) :
    Depends X X :=
  fun _ _ h => h

theorem Depends.comp {A B C : Type}
    {X : Sample → A} {Y : Sample → B}
    (h : Depends X Y) (f : A → C) :
    Depends (f ∘ X) Y :=
  fun ω ω' e => congrArg f (h ω ω' e)

theorem observation_mono {I K : Finset CoordinateName}
    (h : I ⊆ K) :
    Depends (observe I) (observe K) := by
  intro ω ω' e
  funext j
  exact congrFun e ⟨j.1, h j.2⟩

-- Project 11 · P.M01995 · lines 16–17
theorem coordinate_locality {q l : ℕ} {I : Finset CoordinateName}
    (h : (q, l) ∈ I) :
    Depends (coordinate q l) (observe I) :=
  fun _ _ e => congrFun e ⟨(q, l), h⟩

section Renaming

variable {G : Type} [Group G] [MulAction G Sample]

def pull {A : Type} (g : G) (X : Sample → A) : Sample → A :=
  fun ω => X (g⁻¹ • ω)

@[simp]
theorem pull_one {A : Type} (X : Sample → A) :
    pull (1 : G) X = X := by
  funext ω
  simp [pull]

theorem pull_mul {A : Type} (g h : G) (X : Sample → A) :
    pull (g * h) X = pull g (pull h X) := by
  funext ω
  simp [pull, mul_smul]

@[simp]
theorem pull_inv_pull {A : Type} (g : G) (X : Sample → A) :
    pull g⁻¹ (pull g X) = X := by
  rw [← pull_mul, inv_mul_cancel, pull_one]

theorem Depends.pullback {A B : Type}
    {X : Sample → A} {Y : Sample → B}
    (h : Depends X Y) (g : G) :
    Depends (pull g X) (pull g Y) :=
  fun ω ω' e => h (g⁻¹ • ω) (g⁻¹ • ω') e

theorem Depends.fixed {A B : Type}
    {X : Sample → A} {Y : Sample → B}
    (h : Depends X Y) {g : G} (hg : pull g Y = Y) :
    pull g X = X := by
  funext ω
  exact h (g⁻¹ • ω) ω (congrFun hg ω)

structure Renaming (g : G) (I : Finset CoordinateName) : Prop where
  local_action :
    ∀ ω ω' : Sample,
      (∀ j ∈ I, ω j = ω' j) →
      ∀ j ∈ I, (g⁻¹ • ω : Sample) j = (g⁻¹ • ω' : Sample) j
  fixed_outside :
    ∀ j ∉ I, ∀ ω : Sample, (g⁻¹ • ω : Sample) j = ω j

-- Project 11 · P.M01995 · lines 19–22
theorem renaming_locality {g : G} {I : Finset CoordinateName}
    (h : Renaming g I) :
    Depends (pull g (observe I)) (observe I) := by
  intro ω ω' e
  have key := h.local_action ω ω' fun j hj => congrFun e ⟨j, hj⟩
  funext j
  exact key j.1 j.2

theorem Renaming.identity (I : Finset CoordinateName) :
    Renaming (1 : G) I := by
  constructor
  · intro ω ω' h j hj
    simpa using h j hj
  · intro j _ ω
    simp

theorem Renaming.mono {g : G} {I K : Finset CoordinateName}
    (h : Renaming g I) (hIK : I ⊆ K) :
    Renaming g K := by
  constructor
  · intro ω ω' e j hj
    by_cases hji : j ∈ I
    · exact h.local_action ω ω' (fun k hk => e k (hIK hk)) j hji
    · rw [h.fixed_outside j hji ω, h.fixed_outside j hji ω']
      exact e j hj
  · intro j hj ω
    exact h.fixed_outside j (fun hji => hj (hIK hji)) ω

theorem Renaming.mul {g h : G} {I : Finset CoordinateName}
    (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I := by
  constructor
  · intro ω ω' e j hj
    simp only [mul_inv_rev, mul_smul]
    exact hh.local_action (g⁻¹ • ω) (g⁻¹ • ω')
      (hg.local_action ω ω' e) j hj
  · intro j hj ω
    simp only [mul_inv_rev, mul_smul]
    rw [hh.fixed_outside j hj, hg.fixed_outside j hj]

theorem Renaming.fixed_coordinate {g : G} {I : Finset CoordinateName}
    (h : Renaming g I) {q l : ℕ} (hj : (q, l) ∉ I) :
    pull g (coordinate q l) = coordinate q l := by
  funext ω
  exact h.fixed_outside (q, l) hj ω

end Renaming

-- Project 11 · P.M01995 · lines 24–36
theorem modulus_strict_decay {n : ℕ} {q : ℕ → ℕ} {J : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have hstep := hq b (by omega)
      have hpos : (0 : ℝ) < q (b + 1) := by
        exact_mod_cast (show 0 < q (b + 1) by
          have := hmin (b + 1)
          omega)
      have hpow : (1 : ℝ) < J ^ 45 :=
        one_lt_pow₀ hJ (by decide)
      have hlt : (q (b + 1) : ℝ) < q b := by
        nlinarith [mul_pos hpos (sub_pos.mpr hpow)]
      exact_mod_cast hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact step.trans (ih h (by omega))
    · subst a
      exact step

def translate {k : ℕ} (X : Sample → ZMod k)
    (S : Sample → ℤ) : Sample → ZMod k :=
  fun ω => X ω + (S ω : ZMod k)

def representative {k : ℕ} (X : Sample → ZMod k) :
    Sample → ℤ :=
  fun ω => (X ω).val

theorem representative_cast {k : ℕ} [NeZero k]
    (X : Sample → ZMod k) (ω : Sample) :
    (representative X ω : ZMod k) = X ω := by
  simp only [representative, Int.cast_natCast]
  exact ZMod.natCast_zmod_val (X ω)

def translationFailure {k : ℕ} (X Y : Sample → ZMod k)
    (S : Sample → ℤ) : Sample → Prop :=
  fun ω => Y ω ≠ translate X S ω

def carryFailure {k : ℕ} (X : Sample → ZMod k)
    (S : Sample → ℤ) : Sample → Prop :=
  fun ω =>
    representative (translate X S) ω ≠ representative X ω + S ω

def pair {A B : Type} (X : Sample → A) (Y : Sample → B) :
    Sample → A × B :=
  fun ω => (X ω, Y ω)

theorem Depends.pairing {A B C : Type}
    {X : Sample → A} {Y : Sample → B} {Z : Sample → C}
    (hX : Depends X Z) (hY : Depends Y Z) :
    Depends (pair X Y) Z :=
  fun ω ω' e => Prod.ext (hX ω ω' e) (hY ω ω' e)

section Probability

variable (G : Type) [Group G] [MulAction G Sample]

/-- Probability laws used by the box construction. The event functional
is invariant under the specified action on samples. -/
structure ProbabilityLaw where
  mass : (Sample → Prop) → ℝ
  uniform : {A : Type} → (Sample → A) → Prop
  independent : {A B : Type} → (Sample → A) → (Sample → B) → Prop
  mass_empty : mass (fun _ => False) = 0
  mass_mono :
    ∀ {E H : Sample → Prop}, (∀ ω, E ω → H ω) → mass E ≤ mass H
  mass_union :
    ∀ E H : Sample → Prop,
      mass (fun ω => E ω ∨ H ω) ≤ mass E + mass H
  mass_pull :
    ∀ (g : G) (E : Sample → Prop), mass (pull g E) = mass E
  coordinate_uniform :
    ∀ q l : ℕ, 2 ≤ q → uniform (coordinate q l)
  observation_uniform :
    ∀ I : Finset CoordinateName, uniform (observe I)
  uniform_pull :
    ∀ {A : Type} {X : Sample → A}, uniform X →
      ∀ g : G, uniform (pull g X)
  independent_symm :
    ∀ {A B : Type} {X : Sample → A} {Y : Sample → B},
      independent X Y → independent Y X
  independent_mono :
    ∀ {A B C D : Type}
      {X : Sample → A} {Y : Sample → B}
      {U : Sample → C} {V : Sample → D},
      independent X Y → Depends U X → Depends V Y → independent U V
  coordinate_independent :
    ∀ {q l : ℕ} {I : Finset CoordinateName},
      (q, l) ∉ I → independent (coordinate q l) (observe I)
  independent_join :
    ∀ {A B C : Type}
      {X : Sample → A} {Y : Sample → B} {T : Sample → C},
      independent X Y → independent (pair X Y) T →
      independent X (pair T Y)
  carry_bound :
    ∀ {k : ℕ} [NeZero k] {X : Sample → ZMod k}
      {S : Sample → ℤ} {m : ℝ},
      uniform X → independent X S →
      (∀ ω, |(S ω : ℝ)| ≤ m) →
      mass (carryFailure X S) ≤ m / k
  match_uniform :
    ∀ {A B : Type} {X Y : Sample → A} {T : Sample → B},
      uniform X → uniform Y → independent X T → independent Y T →
      ∃ g : G, pull g X = Y ∧ pull g T = T
  realize_translation :
    ∀ {k : ℕ} [NeZero k] {A : Type}
      {X : Sample → ZMod k} {Y : Sample → A}
      (S : Sample → ℤ),
      uniform X → independent X Y → Depends S Y →
      ∃ g : G, pull g X = translate X S ∧ pull g Y = Y

/-- A chain of elementary boxes. Each box changes its first coordinate
by the indicated multiple of its second coordinate. -/
structure BoxChain (p n : ℕ) (q : ℕ → ℕ) where
  index : ℕ → ℕ
  generator : Fin n → G
  support :
    ∀ i : Fin n,
      Renaming (generator i)
        {(q i, index i), (q (i.val + 1), index (i.val + 1))}
  shear :
    ∀ i : Fin n,
      pull (generator i) (coordinate (q i) (index i)) =
        translate (coordinate (q i) (index i))
          (fun ω =>
            (p : ℤ) * representative
              (coordinate (q (i.val + 1)) (index (i.val + 1))) ω)

end Probability

namespace BoxChain

variable {G : Type} [Group G] [MulAction G Sample]
variable {p n : ℕ} {q : ℕ → ℕ}

def name (c : BoxChain G p n q) (i : ℕ) : CoordinateName :=
  (q i, c.index i)

def X (c : BoxChain G p n q) (i : ℕ) : Sample → ZMod (q i) :=
  coordinate (q i) (c.index i)

theorem locality (c : BoxChain G p n q)
    {I : Finset CoordinateName} {i : ℕ} (hi : c.name i ∈ I) :
    Depends (c.X i) (observe I) :=
  coordinate_locality hi

theorem name_mem (c : BoxChain G p n q)
    {I : Finset CoordinateName}
    (hI : ∀ i < n, c.name i ∈ I)
    {i : ℕ} (hi : i ≤ n) :
    c.name i ∈ insert (c.name n) I := by
  rcases hi.lt_or_eq with h | h
  · exact Finset.mem_insert_of_mem (hI i h)
  · subst i
    exact Finset.mem_insert_self _ _

theorem generator_renaming (c : BoxChain G p n q)
    {I : Finset CoordinateName}
    (hI : ∀ i < n, c.name i ∈ I) (i : Fin n) :
    Renaming (c.generator i) (insert (c.name n) I) := by
  apply (c.support i).mono
  intro j hj
  rcases Finset.mem_insert.mp hj with h | h
  · subst j
    exact c.name_mem hI i.isLt.le
  · rw [Finset.mem_singleton.mp h]
    exact c.name_mem hI (Nat.succ_le_of_lt i.isLt)

theorem generator_fixed_before (c : BoxChain G p n q)
    {J : ℝ} (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    (i : Fin n) {j : ℕ} (hj : j < i.val) :
    pull (c.generator i) (c.X j) = c.X j := by
  apply (c.support i).fixed_coordinate
  intro hmem
  have h₁ := modulus_strict_decay hJ hq hmin hj i.isLt.le
  have h₂ := modulus_strict_decay hJ hq hmin
    (show j < i.val + 1 by omega) (Nat.succ_le_of_lt i.isLt)
  rcases Finset.mem_insert.mp hmem with h | h
  · have heq : q j = q i := congrArg Prod.fst h
    omega
  · have heq : q j = q (i.val + 1) :=
      congrArg Prod.fst (Finset.mem_singleton.mp h)
    omega

end BoxChain

section Geometry

variable (G F : Type) [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]

/-- The isometric action commutes with radial scaling.
The last law is the homogeneous distance law of a metric cone. -/
structure ConeAction : Prop where
  isometry :
    ∀ (g : G) (x y : F), dist (g • x) (g • y) = dist x y
  commute :
    ∀ (g : G) (a : ℝ≥0) (x : F), g • (a • x) = a • (g • x)
  radial_distance :
    ∀ (a : ℝ≥0) (x y : F),
      dist (a • x) (a • y) = (a : ℝ) * dist x y

def Supported {A : Type} (Z : Sample → A) (u : F) : Prop :=
  ∀ g : G, pull g Z = Z → g • u = u

end Geometry

section Support

variable {G F : Type} [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]

theorem Supported.mono {A B : Type}
    {X : Sample → A} {Y : Sample → B} {u : F}
    (hu : Supported G F X u) (hXY : Depends X Y) :
    Supported G F Y u :=
  fun g hg => hu g (hXY.fixed hg)

theorem Supported.same_action {A : Type}
    {X : Sample → A} {u : F}
    (hu : Supported G F X u) {g h : G}
    (heq : pull g X = pull h X) :
    g • u = h • u := by
  have hfix : pull (h⁻¹ * g) X = X := by
    rw [pull_mul, heq, pull_inv_pull]
  have hact := hu (h⁻¹ * g) hfix
  rw [mul_smul] at hact
  calc
    g • u = h • (h⁻¹ • (g • u)) := (smul_inv_smul h (g • u)).symm
    _ = h • u := by rw [hact]

theorem Supported.smul (action : ConeAction G F)
    {A : Type} {X : Sample → A} {u : F}
    (hu : Supported G F X u) (a : ℝ≥0) :
    Supported G F X (a • u) := by
  intro g hg
  rw [action.commute, hu g hg]

end Support

section Arithmetic

-- Project 11 · P.M01995 · lines 119–127
theorem preceding_shift_bound {p r : ℕ} [Fact p.Prime]
    {s : ℤ} {m : ℝ}
    (h : |(((p : ℤ) ^ (r + 1) * s : ℤ) : ℝ)| ≤ m) :
    |(((p : ℤ) ^ r * s : ℤ) : ℝ)| ≤ m := by
  have hp : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpow : 0 ≤ (p : ℝ) ^ r := by positivity
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  push_cast at h ⊢
  rw [pow_succ, abs_mul, abs_mul, abs_of_nonneg hpow,
    abs_of_nonneg hp0] at h
  rw [abs_mul, abs_of_nonneg hpow]
  have hnonneg := mul_nonneg hpow (abs_nonneg (s : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left hp hnonneg]

-- Project 11 · P.M01995 · lines 143–152
theorem carry_error_bound {n : ℕ} {q : ℕ → ℕ} {J m : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    (hm : m * J ^ 5 ≤ q n)
    {k : ℕ} (hk : k ≤ n) :
    m / q k ≤ J⁻¹ ^ 5 := by
  have hlast : (q n : ℝ) ≤ q k := by
    rcases hk.lt_or_eq with h | h
    · exact_mod_cast (modulus_strict_decay hJ hq hmin h le_rfl).le
    · subst k
      exact le_rfl
  have hkpos : (0 : ℝ) < q k := by
    exact_mod_cast (show 0 < q k by
      have := hmin k
      omega)
  have hJpos : 0 < J := by linarith
  rw [div_le_iff₀ hkpos, inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : 0 < J ^ 5)]
  nlinarith

-- Project 11 · P.M01995 · lines 234–237
theorem accumulated_error_bound {r : ℕ} {J : ℝ}
    (hJ : 1 < J) (hr : (r : ℝ) ≤ J) :
    (r : ℝ) * J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := by
  have hJpos : 0 < J := by linarith
  have hinv : J * J⁻¹ = 1 := mul_inv_cancel₀ hJpos.ne'
  calc
    (r : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = J⁻¹ ^ 4 := by
      calc
        J * J⁻¹ ^ 5 = (J * J⁻¹) * J⁻¹ ^ 4 := by ring
        _ = J⁻¹ ^ 4 := by rw [hinv, one_mul]
    _ ≤ J⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hJ.le) (by decide)

-- Project 11 · P.M01995 · lines 261–271
theorem radial_normalization {l : ℝ≥0} {lower : ℝ}
    (hl : (2 : ℝ) ≤ l) (hlower : (l : ℝ) / 2 ≤ lower) :
    0 < lower.toNNReal ∧
      ((l / lower.toNNReal : ℝ≥0) : ℝ) ≤ 2 := by
  have hpos : 0 < lower := by linarith
  have hcoe : (lower.toNNReal : ℝ) = lower :=
    Real.coe_toNNReal _ hpos.le
  constructor
  · rw [← NNReal.coe_pos, hcoe]
    exact hpos
  · rw [NNReal.coe_div, hcoe, div_le_iff₀ hpos]
    nlinarith

end Arithmetic

section Propagation

variable {G F : Type} [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]
variable {p n : ℕ} [Fact p.Prime] [NeZero p]
    {q : ℕ → ℕ} [∀ i, NeZero (q i)]

/-- The error estimate carried by the induction through the boxes. -/
def Propagates (law : ProbabilityLaw G) (c : BoxChain G p n q)
    (I : Finset CoordinateName) (m J : ℝ) (r : ℕ) (γ : G) : Prop :=
  ∀ {Γ : Type} (T : Sample → Γ) (S : Γ → ℤ) (τ : G),
    law.independent T (observe (insert (c.name n) I)) →
    (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) →
    pull τ (observe I) = observe I →
    pull τ (c.X n) = translate (c.X n) (S ∘ T) →
    law.mass
      (translationFailure (pull γ (c.X (n - r)))
        (pull τ (pull γ (c.X (n - r))))
        (fun ω => (p : ℤ) ^ r * S (T ω))) ≤
      (r : ℝ) * J⁻¹ ^ 5

-- Project 11 · P.M01995 · lines 108–118 and 153–174
theorem shear_failure_inclusion
    {k l : ℕ} {X : Sample → ZMod k} {Y : Sample → ZMod l}
    {τ : G} (hX : pull τ X = X)
    (p r : ℕ) (S : Sample → ℤ) :
    ∀ ω,
      translationFailure
        (translate X (fun ω => (p : ℤ) * representative Y ω))
        (pull τ (translate X (fun ω => (p : ℤ) * representative Y ω)))
        (fun ω => (p : ℤ) ^ (r + 1) * S ω) ω →
      translationFailure Y (pull τ Y)
          (fun ω => (p : ℤ) ^ r * S ω) ω ∨
        carryFailure Y (fun ω => (p : ℤ) ^ r * S ω) ω := by
  intro ω h
  by_contra hbad
  simp only [translationFailure, carryFailure, not_or, ne_eq,
    not_not] at hbad
  have hy :
      representative (pull τ Y) ω =
        representative Y ω + (p : ℤ) ^ r * S ω := by
    have heq := hbad.1
    have hcarry := hbad.2
    unfold representative at hcarry ⊢
    rw [heq]
    exact hcarry
  have hx : X (τ⁻¹ • ω) = X ω := congrFun hX ω
  apply h
  change
    X (τ⁻¹ • ω) +
        (((p : ℤ) * representative (pull τ Y) ω : ℤ) : ZMod k) =
      X ω + (((p : ℤ) * representative Y ω : ℤ) : ZMod k) +
        (((p : ℤ) ^ (r + 1) * S ω : ℤ) : ZMod k)
  rw [hx, hy, pow_succ]
  push_cast
  ring

-- Project 11 · P.M01995 · lines 39–174
theorem propagate_box_translation
    (law : ProbabilityLaw G) (action : ConeAction G F)
    (c : BoxChain G p n q)
    {I : Finset CoordinateName} {u : F} {e m J : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ i : Fin n, dist (c.generator i • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : G,
      Renaming γ (insert (c.name n) I) ∧
      dist (γ • u) u ≤ (r : ℝ) * e ∧
      (∀ k < n - r, pull γ (c.X k) = c.X k) ∧
      Propagates law c I m J r γ := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.identity _, by simp, ?_, ?_⟩
    · intro k _
      exact pull_one _
    · intro Γ T S τ _ _ _ hτ
      have hempty :
          law.mass (fun _ => False) ≤ (0 : ℕ) * (J⁻¹ ^ 5 : ℝ) := by
        rw [law.mass_empty]
        simp
      refine (law.mass_mono ?_).trans hempty
      intro ω h
      apply h
      rw [Nat.sub_zero, pull_one, hτ]
      simp [translate, Function.comp_apply]
  | succ r ih =>
    intro hr
    obtain ⟨γ, hγ, hdγ, hfix, hprop⟩ := ih (by omega)
    let k := n - (r + 1)
    have hk : k < n := by
      dsimp [k]
      omega
    have hindex : n - r = k + 1 := by
      dsimp [k]
      omega
    let i : Fin n := ⟨k, hk⟩
    have hstep :
        pull (c.generator i) (c.X k) =
          translate (c.X k)
            (fun ω => (p : ℤ) * representative (c.X (k + 1)) ω) :=
      c.shear i
    refine ⟨γ * c.generator i, hγ.mul (c.generator_renaming hI i),
      ?_, ?_, ?_⟩
    · rw [mul_smul]
      calc
        dist (γ • (c.generator i • u)) u ≤
            dist (γ • (c.generator i • u)) (γ • u) +
              dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + (r : ℝ) * e := by
          rw [action.isometry]
          exact add_le_add (he i) hdγ
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · intro j hj
      have hji : j < i.val := hj
      rw [pull_mul, c.generator_fixed_before hJ hq hmin i hji]
      exact hfix j (by omega)
    · intro Γ T S τ hT hS hτI hτn
      let Y := pull γ (c.X (k + 1))
      have hγk : pull γ (c.X k) = c.X k :=
        hfix k (by omega)
      have hτk : pull τ (c.X k) = c.X k :=
        (c.locality (hI k hk)).fixed hτI
      have hform :
          pull (γ * c.generator i) (c.X k) =
            translate (c.X k)
              (fun ω => (p : ℤ) * representative Y ω) := by
        rw [pull_mul, hstep]
        funext ω
        have hx : c.X k (γ⁻¹ • ω) = c.X k ω :=
          congrFun hγk ω
        change
          c.X k (γ⁻¹ • ω) +
              (((p : ℤ) * representative Y ω : ℤ) : ZMod (q k)) =
            c.X k ω +
              (((p : ℤ) * representative Y ω : ℤ) : ZMod (q k))
        rw [hx]
      have hSprev :
          ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m :=
        fun ω => preceding_shift_bound (p := p) (r := r) (hS ω)
      have hprev := hprop T S τ hT hSprev hτI hτn
      rw [hindex] at hprev
      have hYuniform : law.uniform Y :=
        law.uniform_pull
          (law.coordinate_uniform (q (k + 1)) (c.index (k + 1))
            (hmin (k + 1))) γ
      have hYlocal :
          Depends Y (observe (insert (c.name n) I)) :=
        ((c.locality (c.name_mem hI (show k + 1 ≤ n by omega))).pullback γ).trans
          (renaming_locality hγ)
      have hYind :
          law.independent Y (fun ω => (p : ℤ) ^ r * S (T ω)) :=
        law.independent_mono (law.independent_symm hT) hYlocal
          ((Depends.refl T).comp (fun t => (p : ℤ) ^ r * S t))
      have hcarry :=
        (law.carry_bound hYuniform hYind hSprev).trans
          (carry_error_bound hJ hq hmin hm (show k + 1 ≤ n by omega))
      change law.mass
        (translationFailure (pull (γ * c.generator i) (c.X k))
          (pull τ (pull (γ * c.generator i) (c.X k)))
          (fun ω => (p : ℤ) ^ (r + 1) * S (T ω))) ≤ _
      rw [hform]
      refine (law.mass_mono
        (shear_failure_inclusion (Y := Y) hτk p r (S ∘ T))).trans ?_
      refine (law.mass_union _ _).trans ?_
      calc
        _ ≤ (r : ℝ) * J⁻¹ ^ 5 + J⁻¹ ^ 5 :=
          add_le_add hprev hcarry
        _ = ((r + 1 : ℕ) : ℝ) * J⁻¹ ^ 5 := by push_cast; ring

end Propagation

section Conjugation

variable {G F : Type} [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]
variable {p n : ℕ} [Fact p.Prime] [NeZero p]
    {q : ℕ → ℕ} [∀ i, NeZero (q i)]

/-- An approximate translation fixes the auxiliary variable, has a
small exceptional event, and moves the cone point by at most `d`. -/
def ApproximateTranslation (law : ProbabilityLaw G)
    {A : Type} {k : ℕ} (Z : Sample → A)
    (x : A → ZMod k) (u : F) (p r : ℕ) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : Sample → Γ) (S : Γ → ℤ),
    law.independent T Z →
    (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ r ∣ S (T ω)) →
    ∃ g : G, pull g T = T ∧
      law.mass
        (translationFailure (x ∘ Z) (pull g (x ∘ Z)) (S ∘ T)) ≤
          J⁻¹ ^ 3 ∧
      dist (g • u) u ≤ d

-- Project 11 · P.M01995 · lines 238–259
theorem conjugate_displacement
    (action : ConeAction G F)
    {γ τ : G} {u : F} {e : ℝ} {r n : ℕ}
    (hτ : τ • u = u)
    (hγ : dist (γ • u) u ≤ (r : ℝ) * e)
    (hr : r ≤ n) (he : 0 ≤ e)
    {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    dist ((γ⁻¹ * τ * γ) • (a • u)) (a • u) ≤
      4 * (n : ℝ) * e := by
  have hconj :
      dist ((γ⁻¹ * τ * γ) • u) u =
        dist (τ • (γ • u)) (γ • u) := by
    rw [mul_smul, mul_smul, ← action.isometry γ,
      smul_inv_smul]
  have hbound : dist ((γ⁻¹ * τ * γ) • u) u ≤ 2 * (n * e) := by
    rw [hconj]
    have ht := dist_triangle (τ • (γ • u)) (τ • u) (γ • u)
    rw [action.isometry, hτ, dist_comm u] at ht
    have hre : (r : ℝ) * e ≤ n * e :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) he
    nlinarith
  rw [action.commute, action.radial_distance]
  have ha0 : (0 : ℝ) ≤ a := a.property
  calc
    (a : ℝ) * dist ((γ⁻¹ * τ * γ) • u) u ≤
        (a : ℝ) * (2 * (n * e)) :=
      mul_le_mul_of_nonneg_left hbound ha0
    _ ≤ 2 * (2 * (n * e)) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 4 * (n : ℝ) * e := by ring

-- Project 11 · P.M01995 · lines 176–259
theorem initial_box_translation
    (law : ProbabilityLaw G) (action : ConeAction G F)
    (c : BoxChain G p n q)
    {I : Finset CoordinateName} {u : F} {e m J : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I)
    (hu : Supported G F (observe I) u)
    (he : ∀ i : Fin n, dist (c.generator i • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n)
    (hnJ : (n : ℝ) ≤ J)
    (i : Fin n)
    (x : ObservationSpace (insert (c.name n) I) → ZMod (q i))
    (hx : x ∘ observe (insert (c.name n) I) = c.X i)
    {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    ApproximateTranslation law (observe (insert (c.name n) I))
      x (a • u) p (n - i.val) m J (4 * n * e) := by
  intro Γ T S hT hS
  let Z := observe (insert (c.name n) I)
  let r := n - i.val
  have hr : r ≤ n := Nat.sub_le _ _
  have hindex : n - r = i.val := by
    dsimp [r]
    omega
  obtain ⟨γ, hγ, hdγ, _, hprop⟩ :=
    propagate_box_translation law action c hJ hq hmin hI he hm r hr
  let quotient : Γ → ℤ := fun t => S t / (p : ℤ) ^ r
  have hquotient :
      ∀ ω, (p : ℤ) ^ r * quotient (T ω) = S (T ω) :=
    fun ω => Int.mul_ediv_cancel' (hS ω).2
  have hZuniform : law.uniform Z := law.observation_uniform _
  have hγind : law.independent (pull γ Z) T :=
    law.independent_mono (law.independent_symm hT)
      (renaming_locality hγ) (Depends.refl T)
  obtain ⟨γ₁, hγ₁Z, hγ₁T⟩ :=
    law.match_uniform hZuniform (law.uniform_pull hZuniform γ)
      (law.independent_symm hT) hγind
  have hnind : law.independent (c.X n) (observe I) :=
    law.coordinate_independent hnI
  have hnlocal : Depends (c.X n) Z :=
    c.locality (Finset.mem_insert_self _ _)
  have hIlocal : Depends (observe I) Z :=
    observation_mono (Finset.subset_insert _ _)
  have hpair :
      law.independent (pair (c.X n) (observe I)) T :=
    law.independent_mono (law.independent_symm hT)
      (hnlocal.pairing hIlocal) (Depends.refl T)
  have hind :
      law.independent (c.X n) (pair T (observe I)) :=
    law.independent_join hnind hpair
  have hquotlocal :
      Depends (quotient ∘ T) (pair T (observe I)) := by
    intro ω ω' h
    exact congrArg quotient (congrArg Prod.fst h)
  have hnuniform : law.uniform (c.X n) :=
    law.coordinate_uniform _ _ (hmin n)
  obtain ⟨τ, hτn, hτpair⟩ :=
    law.realize_translation (quotient ∘ T) hnuniform hind hquotlocal
  have hτT : pull τ T = T :=
    funext fun ω => congrArg Prod.fst (congrFun hτpair ω)
  have hτI : pull τ (observe I) = observe I :=
    funext fun ω => congrArg Prod.snd (congrFun hτpair ω)
  have hinvT : pull γ₁⁻¹ T = T := by
    calc
      pull γ₁⁻¹ T = pull γ₁⁻¹ (pull γ₁ T) := by rw [hγ₁T]
      _ = T := pull_inv_pull _ _
  have hsame : pull γ₁ (c.X i) = pull γ (c.X i) := by
    rw [← hx]
    change x ∘ pull γ₁ Z = x ∘ pull γ Z
    rw [hγ₁Z]
  refine ⟨γ₁⁻¹ * τ * γ₁, ?_, ?_, ?_⟩
  · rw [pull_mul, pull_mul, hγ₁T, hτT, hinvT]
  · have hquotbound :
        ∀ ω, |(((p : ℤ) ^ r * quotient (T ω) : ℤ) : ℝ)| ≤ m := by
      intro ω
      rw [hquotient]
      exact (hS ω).1
    have hkey := hprop T quotient τ hT hquotbound hτI hτn
    rw [hindex] at hkey
    have hshift :
        (fun ω => (p : ℤ) ^ r * quotient (T ω)) = S ∘ T :=
      funext hquotient
    rw [hshift] at hkey
    have htranslate :
        translate (c.X i) (S ∘ T) =
          pull γ₁⁻¹ (translate (pull γ₁ (c.X i)) (S ∘ T)) := by
      calc
        translate (c.X i) (S ∘ T) =
            translate (pull γ₁⁻¹ (pull γ₁ (c.X i)))
              (S ∘ pull γ₁⁻¹ T) := by
                rw [pull_inv_pull, hinvT]
        _ = pull γ₁⁻¹ (translate (pull γ₁ (c.X i)) (S ∘ T)) := rfl
    have hevent :
        translationFailure (c.X i)
            (pull (γ₁⁻¹ * τ * γ₁) (c.X i)) (S ∘ T) =
          pull γ₁⁻¹
            (translationFailure (pull γ₁ (c.X i))
              (pull τ (pull γ₁ (c.X i))) (S ∘ T)) := by
      rw [pull_mul, pull_mul]
      funext ω
      change
        (pull γ₁⁻¹ (pull τ (pull γ₁ (c.X i))) ω ≠
          translate (c.X i) (S ∘ T) ω) = _
      rw [htranslate]
      rfl
    rw [hx, hevent, law.mass_pull, hsame]
    exact hkey.trans
      (accumulated_error_bound hJ ((Nat.cast_le.mpr hr).trans hnJ))
  · have huZ : Supported G F Z u := hu.mono hIlocal
    have hsameu : γ₁ • u = γ • u :=
      huZ.same_action hγ₁Z
    have hτu : τ • u = u := hu τ hτI
    have he0 : 0 ≤ e := dist_nonneg.trans (he i)
    have hdγ₁ : dist (γ₁ • u) u ≤ (r : ℝ) * e := by
      rw [hsameu]
      exact hdγ
    exact conjugate_displacement action hτu hdγ₁ hr he0 ha

end Conjugation

section Projection

variable {G F : Type} [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]

abbrev BoxSample (p n : ℕ) := Sample → Fin n → ZMod (p ^ n)

def component {p n : ℕ} (E : BoxSample p n) (i : Fin n) :
    Sample → ZMod (p ^ n) :=
  fun ω => E ω i

def remaining {p n : ℕ} (E : BoxSample p n) (i : Fin n) :
    Sample → ({j : Fin n // j ≠ i} → ZMod (p ^ n)) :=
  fun ω j => E ω j.1

def residueVector {p n : ℕ} {q : ℕ → ℕ}
    (c : BoxChain G p n q) : BoxSample p n :=
  fun ω i => (representative (c.X i) ω : ZMod (p ^ n))

def shiftedSample {p n : ℕ} (E H : BoxSample p n) : BoxSample p n :=
  fun ω i => E ω i + H ω i

-- Project 11 · P.M01995 · lines 310–313
theorem residue_vector_locality {p n : ℕ} {q : ℕ → ℕ}
    (c : BoxChain G p n q) {I : Finset CoordinateName}
    (hI : ∀ i < n, c.name i ∈ I) :
    Depends (residueVector c) (observe (insert (c.name n) I)) := by
  intro ω ω' h
  funext i
  have hi : c.X i ω = c.X i ω' :=
    c.locality (Finset.mem_insert_of_mem (hI i i.isLt)) ω ω' h
  simp only [residueVector, representative]
  rw [hi]

/-- The product sampling laws needed for the projection argument. -/
structure ProductSampling (law : ProbabilityLaw G) (p n : ℕ) : Prop where
  fresh :
    ∀ {A : Type} (Z : Sample → A), law.uniform Z →
      ∃ E : BoxSample p n, law.uniform E ∧ law.independent E Z
  component_uniform :
    ∀ {E : BoxSample p n}, law.uniform E →
      ∀ i : Fin n, law.uniform (component E i)
  split_independent :
    ∀ {E : BoxSample p n}, law.uniform E →
      ∀ i : Fin n, law.independent (component E i) (remaining E i)
  shift :
    ∀ {A : Type} {Z : Sample → A} {E H : BoxSample p n},
      law.uniform E → law.independent E Z → Depends H Z →
      law.uniform (shiftedSample E H) ∧
        law.independent (shiftedSample E H) Z

/-- Cone sums and projections used to isolate one independent coordinate. -/
structure ProjectionData (law : ProbabilityLaw G) (F : Type)
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F] where
  join : F → F → F
  sum : {n : ℕ} → Finset (Fin n) → (Fin n → F) → F
  regular : F → Prop
  project : {A : Type} → (Sample → A) → F → F
  project_fixed :
    ∀ {A : Type} {Z : Sample → A} {u : F},
      Supported G F Z u → project Z u = u
  project_nonexpansive :
    ∀ {A : Type} (Z : Sample → A) (u v : F),
      dist (project Z u) (project Z v) ≤ dist u v
  project_same :
    ∀ {A B : Type} {X : Sample → A} {Y : Sample → B},
      Depends X Y → Depends Y X → ∀ u : F, project X u = project Y u
  scale_join :
    ∀ (a : ℝ≥0) (u v : F), a • join u v = join (a • u) (a • v)
  regular_scale :
    ∀ {u : F}, regular u → ∀ a : ℝ≥0, regular (a • u)
  sum_regular :
    ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → F),
      (∀ i ∈ s, regular (f i)) → regular (sum s f)
  sum_supported :
    ∀ {A : Type} {n : ℕ} (Z : Sample → A)
      (s : Finset (Fin n)) (f : Fin n → F),
      (∀ i ∈ s, Supported G F Z (f i)) →
        Supported G F Z (sum s f)
  peel :
    ∀ {p n : ℕ} {E : BoxSample p n} {f : Fin n → F},
      law.uniform E →
      (∀ i, regular (f i) ∧ Supported G F (component E i) (f i)) →
      ∀ i : Fin n,
        sum Finset.univ f = join (f i) (sum (Finset.univ.erase i) f)
  project_split :
    ∀ {A B C : Type}
      {X : Sample → A} {Y : Sample → B} {Z : Sample → C}
      {x y u : F},
      law.independent X Y → law.independent (pair X Y) Z →
      regular x → Supported G F X x →
      regular y → Supported G F Y y →
      Supported G F Z u →
      project (pair X Z) (join (join x y) u) =
        join x (project Z u)

/-- Each coordinate model depends only on its own residue. -/
structure CoordinateModel {law : ProbabilityLaw G}
    (D : ProjectionData law F) (p n : ℕ) where
  point : Fin n → (Sample → ZMod (p ^ n)) → F
  good :
    ∀ (i : Fin n) {X : Sample → ZMod (p ^ n)},
      law.uniform X →
      D.regular (point i X) ∧ Supported G F X (point i X)

namespace CoordinateModel

variable {law : ProbabilityLaw G} {D : ProjectionData law F}
    {p n : ℕ}

def scaledPoints (L : CoordinateModel D p n) (b : ℝ≥0)
    (E : BoxSample p n) (i : Fin n) : F :=
  b • L.point i (component E i)

def aggregate (L : CoordinateModel D p n) (b : ℝ≥0)
    (E : BoxSample p n) : F :=
  D.sum Finset.univ (L.scaledPoints b E)

-- Project 11 · P.M01995 · lines 282–289
theorem scaled_points_good (L : CoordinateModel D p n)
    (action : ConeAction G F) (sampling : ProductSampling law p n)
    (b : ℝ≥0) {E : BoxSample p n} (hE : law.uniform E)
    (i : Fin n) :
    D.regular (L.scaledPoints b E i) ∧
      Supported G F (component E i) (L.scaledPoints b E i) := by
  obtain ⟨hgood, hsupport⟩ :=
    L.good i (sampling.component_uniform hE i)
  exact ⟨D.regular_scale hgood b, hsupport.smul action b⟩

-- Project 11 · P.M01995 · lines 290–309
theorem project_aggregate (L : CoordinateModel D p n)
    (action : ConeAction G F) (sampling : ProductSampling law p n)
    {A : Type} {Z : Sample → A} {u : F}
    (hu : Supported G F Z u)
    (b : ℝ≥0) {E : BoxSample p n}
    (hE : law.uniform E) (hind : law.independent E Z)
    (i : Fin n) :
    D.project (pair (component E i) Z)
        (D.join (L.aggregate b E) u) =
      D.join (L.scaledPoints b E i) u := by
  let xs := L.scaledPoints b E
  have hxs :
      ∀ k, D.regular (xs k) ∧ Supported G F (component E k) (xs k) :=
    L.scaled_points_good action sampling b hE
  have hpeel :
      L.aggregate b E =
        D.join (xs i) (D.sum (Finset.univ.erase i) xs) :=
    D.peel hE hxs i
  have hregular :
      D.regular (D.sum (Finset.univ.erase i) xs) :=
    D.sum_regular _ _ (fun k _ => (hxs k).1)
  have hsupport :
      Supported G F (remaining E i)
        (D.sum (Finset.univ.erase i) xs) := by
    apply D.sum_supported
    intro k hk
    apply (hxs k).2.mono
    intro ω ω' e
    exact congrFun e ⟨k, (Finset.mem_erase.mp hk).1⟩
  have hsplit := sampling.split_independent hE i
  have hlocal : Depends (pair (component E i) (remaining E i)) E := by
    intro ω ω' e
    apply Prod.ext
    · exact congrFun e i
    · funext j
      exact congrFun e j.1
  have hpair :
      law.independent (pair (component E i) (remaining E i)) Z :=
    law.independent_mono hind hlocal (Depends.refl Z)
  rw [hpeel, D.project_split hsplit hpair
    (hxs i).1 (hxs i).2 hregular hsupport hu, D.project_fixed hu]

end CoordinateModel

-- Project 11 · P.M01995 · lines 310–317
theorem shifted_component_locality
    {p n : ℕ} {A : Type} {Z : Sample → A}
    {E H : BoxSample p n} (hH : Depends H Z) (i : Fin n) :
    Depends (pair (component (shiftedSample E H) i) Z)
        (pair (component E i) Z) ∧
      Depends (pair (component E i) Z)
        (pair (component (shiftedSample E H) i) Z) := by
  constructor
  · intro ω ω' h
    have hz : Z ω = Z ω' := congrArg Prod.snd h
    have he : E ω i = E ω' i := congrArg Prod.fst h
    have hh : H ω i = H ω' i := congrFun (hH ω ω' hz) i
    apply Prod.ext
    · change E ω i + H ω i = E ω' i + H ω' i
      rw [he, hh]
    · exact hz
  · intro ω ω' h
    have hz : Z ω = Z ω' := congrArg Prod.snd h
    have he : E ω i + H ω i = E ω' i + H ω' i :=
      congrArg Prod.fst h
    have hh : H ω i = H ω' i := congrFun (hH ω ω' hz) i
    rw [hh] at he
    exact Prod.ext (add_right_cancel he) hz

/-- A common projection bounds the displacement of one coordinate
by the displacement of the two aggregate cone points. -/
theorem projected_coordinate_bound
    {law : ProbabilityLaw G} {D : ProjectionData law F}
    {p n : ℕ} (L : CoordinateModel D p n)
    (action : ConeAction G F) (sampling : ProductSampling law p n)
    {A : Type} {Z : Sample → A} {u : F}
    (hu : Supported G F Z u)
    (b : ℝ≥0) {E H : BoxSample p n}
    (hE : law.uniform E) (hind : law.independent E Z)
    (hH : Depends H Z) (i : Fin n) :
    dist
        (D.join (L.scaledPoints b (shiftedSample E H) i) u)
        (D.join (L.scaledPoints b E i) u) ≤
      dist
        (D.join (L.aggregate b (shiftedSample E H)) u)
        (D.join (L.aggregate b E) u) := by
  obtain ⟨hF, hFind⟩ := sampling.shift hE hind hH
  obtain ⟨hforward, hbackward⟩ :=
    shifted_component_locality (E := E) hH i
  have hfirst := L.project_aggregate action sampling hu b hF hFind i
  have hsecond := L.project_aggregate action sampling hu b hE hind i
  rw [← hfirst, ← hsecond, D.project_same hforward hbackward]
  exact D.project_nonexpansive _ _ _

/-- A coordinate comparison uses a uniform independent sample.
The displacement bound holds after adding the observed residue. -/
def CoordinateComparison
    {law : ProbabilityLaw G} {D : ProjectionData law F}
    {p n : ℕ} (L : CoordinateModel D p n)
    {A : Type} (Z : Sample → A) (H : BoxSample p n)
    (i : Fin n) (u : F) (l : ℝ≥0) (d : ℝ) : Prop :=
  ∃ E : BoxSample p n,
    law.uniform E ∧ law.independent E Z ∧
    law.uniform (shiftedSample E H) ∧
    law.independent (shiftedSample E H) Z ∧
    dist
      (D.join (l • L.point i (component (shiftedSample E H) i)) u)
      (D.join (l • L.point i (component E i)) u) ≤ d

/-- The aggregate estimate used before projection. -/
def AggregateComparison
    {law : ProbabilityLaw G} {D : ProjectionData law F}
    {p n : ℕ} (L : CoordinateModel D p n)
    {A : Type} (Z : Sample → A) (H : BoxSample p n)
    (u : F) (b : ℝ≥0) (δ : ℝ) : Prop :=
  ∀ E : BoxSample p n, law.uniform E → law.independent E Z →
    dist
      (D.join (L.aggregate b (shiftedSample E H)) u)
      (D.join (L.aggregate b E) u) ≤ δ

-- Project 11 · P.M01995 · lines 261–317
theorem initial_box_coordinate_comparison
    {law : ProbabilityLaw G} {D : ProjectionData law F}
    {p n : ℕ} {q : ℕ → ℕ}
    (L : CoordinateModel D p n)
    (action : ConeAction G F) (sampling : ProductSampling law p n)
    (c : BoxChain G p n q) {I : Finset CoordinateName}
    {u : F} {l : ℝ≥0} {lower δ : ℝ}
    (hl : (2 : ℝ) ≤ l)
    (hlower : (l : ℝ) / 2 ≤ lower)
    (hδ : 0 ≤ δ)
    (hI : ∀ i < n, c.name i ∈ I)
    (hu : Supported G F (observe I) u)
    (hA : AggregateComparison L (observe (insert (c.name n) I))
      (residueVector c) u lower.toNNReal δ)
    (i : Fin n) :
    CoordinateComparison L (observe (insert (c.name n) I))
      (residueVector c) i ((l / lower.toNNReal) • u) l (2 * δ) := by
  let Z := observe (insert (c.name n) I)
  let b := lower.toNNReal
  let a := l / b
  obtain ⟨hb, ha⟩ := radial_normalization hl hlower
  have hab : a * b = l := by
    have hb0 : b ≠ 0 := hb.ne'
    exact ((div_eq_iff hb0).mp (show l / b = a from rfl)).symm
  have huZ : Supported G F Z u :=
    hu.mono (observation_mono (Finset.subset_insert _ _))
  have hH : Depends (residueVector c) Z :=
    residue_vector_locality c hI
  obtain ⟨E, hE, hind⟩ :=
    sampling.fresh Z (law.observation_uniform _)
  obtain ⟨hF, hFind⟩ := sampling.shift hE hind hH
  refine ⟨E, hE, hind, hF, hFind, ?_⟩
  have hcoord :=
    (projected_coordinate_bound L action sampling huZ b hE hind hH i).trans
      (hA E hE hind)
  have hscale (X : Sample → ZMod (p ^ n)) :
      D.join (l • L.point i X) (a • u) =
        a • D.join (b • L.point i X) u := by
    rw [D.scale_join, smul_smul, hab]
  change dist
      (D.join (l • L.point i
        (component (shiftedSample E (residueVector c)) i)) (a • u))
      (D.join (l • L.point i (component E i)) (a • u)) ≤ 2 * δ
  rw [hscale, hscale, action.radial_distance]
  have ha0 : 0 ≤ (a : ℝ) := a.property
  have ha2 : (a : ℝ) ≤ 2 := ha
  exact (mul_le_mul_of_nonneg_left hcoord ha0).trans
    (mul_le_mul_of_nonneg_right ha2 hδ)

end Projection

section Assembly

variable {G F : Type} [Group G] [MulAction G Sample]
    [MetricSpace F] [MulAction G F] [MulAction ℝ≥0 F]
variable {p n : ℕ} [Fact p.Prime] [NeZero p]
    {q : ℕ → ℕ} [∀ i, NeZero (q i)]

/-- Combine the conjugated box translation with the normalized
single-coordinate projection estimate.

The aggregate comparison and the projection identities are explicit
inputs. This separates the cone algebra from the arithmetic induction.
-/
theorem initial_box_comparison
    (law : ProbabilityLaw G) (action : ConeAction G F)
    (sampling : ProductSampling law p n)
    {D : ProjectionData law F} (L : CoordinateModel D p n)
    (c : BoxChain G p n q)
    {I : Finset CoordinateName} {u : F}
    {l : ℝ≥0} {lower δ e m J : ℝ}
    (hl : (2 : ℝ) ≤ l)
    (hlower : (l : ℝ) / 2 ≤ lower)
    (hδ : 0 ≤ δ)
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I)
    (hu : Supported G F (observe I) u)
    (he : ∀ i : Fin n, dist (c.generator i • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n)
    (hnJ : (n : ℝ) ≤ J)
    (hA : AggregateComparison L (observe (insert (c.name n) I))
      (residueVector c) u lower.toNNReal δ)
    (i : Fin n)
    (x : ObservationSpace (insert (c.name n) I) → ZMod (q i))
    (hx : x ∘ observe (insert (c.name n) I) = c.X i) :
    ApproximateTranslation law (observe (insert (c.name n) I))
        x ((l / lower.toNNReal) • u) p (n - i.val) m J (4 * n * e) ∧
      CoordinateComparison L (observe (insert (c.name n) I))
        (residueVector c) i ((l / lower.toNNReal) • u) l (2 * δ) := by
  have ha := (radial_normalization hl hlower).2
  constructor
  · exact initial_box_translation law action c hJ hq hmin hI hnI hu
      he hm hnJ i x hx ha
  · exact initial_box_coordinate_comparison L action sampling c hl
      hlower hδ hI hu hA i

end Assembly

end RationalAbcReading.Lifts.InitialBox
