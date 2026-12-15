import RationalAbc.Lifts.MetricCone
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pre-operator, radial scaling, and iteration

Reading edition of Alpöge–Anonymous–Claude, Project 11.

* `P.M93595`, lines 11–26, gives congruence and radial scaling.
* `P.M93595`, lines 28–41, gives the diagonal recursion and its invariants.
* `P.M93595`, lines 45–60, gives the iteration argument.
* `P.M40101`, lines 11–18, gives the auxiliary distribution and box laws.
* `P.M40101`, lines 20–60, gives the radix decomposition and change of variables.
* `P.M40101`, lines 62–115, gives commutation with radial scaling.

The model below records the probability, support, box, and projection laws
used by the argument. The radix decomposition is proved directly in `ZMod`.
The cone enters through its nonnegative radial action.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

namespace PreScaling

/-! ## Radix arithmetic -/

namespace Radix

variable {p : ℕ} [NeZero p]

/-- The least significant digit of a residue. -/
def digit (p j : ℕ) [NeZero p] (x : ZMod (p ^ (j + 1))) : ZMod p :=
  (x.val : ZMod p)

/-- The residue obtained by removing the least significant digit. -/
def tail (p j : ℕ) [NeZero p] (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) :=
  ((x.val / p : ℕ) : ZMod (p ^ j))

/-- Reconstruct a residue from its least significant digit and its tail. -/
def join (p j : ℕ) [NeZero p] (a : ZMod p) (b : ZMod (p ^ j)) :
    ZMod (p ^ (j + 1)) :=
  ((a.val + p * b.val : ℕ) : ZMod (p ^ (j + 1)))

private theorem join_bound (j : ℕ) (a : ZMod p) (b : ZMod (p ^ j)) :
    a.val + p * b.val < p ^ (j + 1) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hb)
  rw [pow_succ']
  nlinarith

theorem digit_join (j : ℕ) (a : ZMod p) (b : ZMod (p ^ j)) :
    digit p j (join p j a b) = a := by
  unfold digit join
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (join_bound j a b)]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem tail_join (j : ℕ) (a : ZMod p) (b : ZMod (p ^ j)) :
    tail p j (join p j a b) = b := by
  unfold tail join
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (join_bound j a b)]
  rw [Nat.add_mul_div_left _ _ (NeZero.pos p),
    Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]

theorem join_digit_tail (j : ℕ) (x : ZMod (p ^ (j + 1))) :
    join p j (digit p j x) (tail p j x) = x := by
  have hx : x.val / p < p ^ j := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2
    rw [← pow_succ]
    exact ZMod.val_lt x
  unfold join digit tail
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx,
    Nat.mod_add_div, ZMod.natCast_zmod_val]

-- Project 11 · P.M40101 · lines 24–27
/-- Splitting off one radix digit is a bijection. -/
def split (p j : ℕ) [NeZero p] :
    ZMod (p ^ (j + 1)) ≃ ZMod p × ZMod (p ^ j) where
  toFun x := (digit p j x, tail p j x)
  invFun y := join p j y.1 y.2
  left_inv := join_digit_tail j
  right_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext (digit_join j a b) (tail_join j a b)

theorem digit_add (j : ℕ) (x y : ZMod (p ^ (j + 1))) :
    digit p j (x + y) = digit p j x + digit p j y := by
  have hd : p ∣ p ^ (j + 1) := by
    rw [pow_succ']
    exact dvd_mul_right p _
  let f : ZMod (p ^ (j + 1)) →+* ZMod p := ZMod.castHom hd (ZMod p)
  have hf (z : ZMod (p ^ (j + 1))) : digit p j z = f z := by
    unfold digit
    rw [← map_natCast f z.val, ZMod.natCast_zmod_val]
  rw [hf, hf, hf, map_add]

private theorem lift_tail_cast (j : ℕ) (n : ℕ) :
    (p : ZMod (p ^ (j + 1))) *
        (((n : ZMod (p ^ j)).val : ℕ) : ZMod (p ^ (j + 1))) =
      (p : ZMod (p ^ (j + 1))) * (n : ZMod (p ^ (j + 1))) := by
  have hz :
      (p : ZMod (p ^ (j + 1))) * ((p ^ j : ℕ) : ZMod (p ^ (j + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  have hn := congrArg (fun m : ℕ => (m : ZMod (p ^ (j + 1))))
    (Nat.mod_add_div n (p ^ j))
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  rw [ZMod.val_natCast]
  calc
    _ = (p : ZMod (p ^ (j + 1))) *
        (((n % p ^ j : ℕ) : ZMod (p ^ (j + 1))) +
          ((p ^ j : ℕ) : ZMod (p ^ (j + 1))) *
            ((n / p ^ j : ℕ) : ZMod (p ^ (j + 1)))) := by
              rw [mul_add, ← mul_assoc, hz, zero_mul, add_zero]
    _ = _ := congrArg (fun z : ZMod (p ^ (j + 1)) => (p : ZMod (p ^ (j + 1))) * z) hn

/-- Embed the tail as a multiple of the radix. -/
def liftTail (p j : ℕ) [NeZero p] (b : ZMod (p ^ j)) :
    ZMod (p ^ (j + 1)) :=
  (p : ZMod (p ^ (j + 1))) * (b.val : ZMod (p ^ (j + 1)))

theorem liftTail_add (j : ℕ) (a b : ZMod (p ^ j)) :
    liftTail p j (a + b) = liftTail p j a + liftTail p j b := by
  have h : ((a.val + b.val : ℕ) : ZMod (p ^ j)) = a + b := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold liftTail
  rw [← h, lift_tail_cast, Nat.cast_add, mul_add]

theorem liftTail_injective (p j : ℕ) [NeZero p] :
    Function.Injective (liftTail p j) := by
  intro a b h
  have he : join p j 0 a = join p j 0 b := by
    simpa only [join, ZMod.val_zero, zero_add, Nat.cast_mul, liftTail] using h
  simpa only [tail_join] using congrArg (tail p j) he

theorem reconstruct (j : ℕ) (x : ZMod (p ^ (j + 1))) :
    x = ((digit p j x).val : ZMod (p ^ (j + 1))) +
      liftTail p j (tail p j x) := by
  simpa only [join, Nat.cast_add, Nat.cast_mul, liftTail] using
    (join_digit_tail j x).symm

theorem reconstruct_add (j : ℕ) (x y : ZMod (p ^ (j + 1))) :
    x + y =
      (((digit p j x).val : ZMod (p ^ (j + 1))) +
        ((digit p j y).val : ZMod (p ^ (j + 1)))) +
          liftTail p j (tail p j x + tail p j y) := by
  rw [liftTail_add]
  calc
    x + y =
        (((digit p j x).val : ZMod (p ^ (j + 1))) +
          liftTail p j (tail p j x)) +
        (((digit p j y).val : ZMod (p ^ (j + 1))) +
          liftTail p j (tail p j y)) :=
      congrArg₂ (· + ·) (reconstruct j x) (reconstruct j y)
    _ = _ := by ring

-- Project 11 · P.M40101 · lines 47–60
/-- The second digit and the sum determine precisely the same fibers as
the two digits and the sum of the tails. -/
theorem sum_fiber_iff (j : ℕ) (x y u z : ZMod (p ^ (j + 1))) :
    (digit p j y, x + y) = (digit p j z, u + z) ↔
      (digit p j y, (digit p j x, tail p j x + tail p j y)) =
        (digit p j z, (digit p j u, tail p j u + tail p j z)) := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hsum⟩
    have hd := congrArg (digit p j) hsum
    rw [digit_add, digit_add, hy] at hd
    have hx := add_right_cancel hd
    have ht := hsum
    rw [reconstruct_add j x y, reconstruct_add j u z, hx, hy] at ht
    exact ⟨hy, hx, liftTail_injective p j (add_left_cancel ht)⟩
  · rintro ⟨hy, hx, ht⟩
    refine ⟨hy, ?_⟩
    rw [reconstruct_add j x y, reconstruct_add j u z, hx, hy, ht]

end Radix

/-! ## Probability and cone operations -/

variable {Ω X : Type}

/-- Pair two random variables pointwise. -/
def pair {α β : Type} (A : Ω → α) (B : Ω → β) : Ω → α × β :=
  fun ω => (A ω, B ω)

/-- A function is determined by another function if it is constant on
each of the latter's fibers. -/
def Determined {α β : Type} (A : Ω → α) (B : Ω → β) : Prop :=
  ∀ ω ω', B ω = B ω' → A ω = A ω'

theorem determined_refl {α : Type} (A : Ω → α) : Determined A A :=
  fun _ _ h => h

theorem determined_left {α β : Type} (A : Ω → α) (B : Ω → β) :
    Determined A (pair A B) :=
  fun _ _ h => congrArg Prod.fst h

theorem determined_right {α β : Type} (A : Ω → α) (B : Ω → β) :
    Determined B (pair A B) :=
  fun _ _ h => congrArg Prod.snd h

variable [MulAction ℝ≥0 X]

/-- The laws used by the pre-operator.

`uniform (pair A B)` expresses joint uniformity. In particular, it gives
the independence required by the box and projection laws.

The support laws allow the box identities to be applied only to points
carried by the indicated random variables.
-/
structure Model (Ω X : Type) [MulAction ℝ≥0 X] where
  uniform : {α : Type} → (Ω → α) → Prop
  uniform_map : ∀ {α β : Type} {A : Ω → α} (f : α → β),
    Function.Bijective f → uniform A → uniform (f ∘ A)
  uniform_left : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    uniform (pair A B) → uniform A
  uniform_right : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    uniform (pair A B) → uniform B
  independent_copy : ∀ {α : Type} (A : Ω → α),
    uniform A → ∃ B : Ω → α, uniform (pair A B)
  symmetry : (Ω → Ω) → Prop
  act : (Ω → Ω) → X → X
  uniform_symmetry : ∀ {α : Type} (g : Ω → Ω) (A : Ω → α),
    symmetry g → uniform A → uniform (A ∘ g)
  copy_symmetry : ∀ {α : Type} (A B C : Ω → α),
    uniform (pair A B) → uniform (pair A C) →
      ∃ g : Ω → Ω, symmetry g ∧ A ∘ g = A ∧ B ∘ g = C
  act_smul : ∀ (g : Ω → Ω) (c : ℝ≥0) (x : X),
    symmetry g → act g (c • x) = c • act g x
  box : X → X → X
  box_comm : ∀ x y : X, box x y = box y x
  box_smul : ∀ (c : ℝ≥0) (x y : X),
    box (c • x) (c • y) = c • box x y
  act_box : ∀ (g : Ω → Ω) (x y : X),
    symmetry g → act g (box x y) = box (act g x) (act g y)
  normal : X → Prop
  normal_smul : ∀ (c : ℝ≥0) {x : X}, normal x → normal (c • x)
  supported : {α : Type} → (Ω → α) → X → Prop
  support_mono : ∀ {α β : Type} {A : Ω → α} {B : Ω → β} {x : X},
    Determined A B → supported A x → supported B x
  support_smul : ∀ {α : Type} {A : Ω → α} (c : ℝ≥0) {x : X},
    supported A x → supported A (c • x)
  support_box : ∀ {α : Type} {A : Ω → α} {x y : X},
    supported A x → supported A y → supported A (box x y)
  reference : {α : Type} → (Ω → α) → X
  reference_normal : ∀ {α : Type} {A : Ω → α},
    uniform A → normal (reference A)
  reference_supported : ∀ {α : Type} {A : Ω → α},
    uniform A → supported A (reference A)
  reference_act : ∀ {α : Type} (g : Ω → Ω) (A : Ω → α),
    symmetry g → uniform A → act g (reference A) = reference (A ∘ g)
  reference_fibers : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    Determined A B → Determined B A → reference A = reference B
  reference_pair : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    uniform (pair A B) → reference (pair A B) = box (reference A) (reference B)
  box_rotate : ∀ {α β : Type} {A : Ω → α} {B : Ω → β} {x y z : X},
    uniform (pair A B) → normal x → supported A x →
      supported B y → supported B z → box z (box x y) = box x (box y z)
  box_ray_add : ∀ {α β : Type} {A : Ω → α} {B : Ω → β}
    {x y : X} (s t : ℝ≥0),
    uniform (pair A B) → normal x → supported A x → supported B y →
      box y ((s + t) • x) = box (box y (s • x)) (t • x)
  box_ray_exchange : ∀ {α β : Type} {A : Ω → α} {B : Ω → β}
    {x y z : X} (s t : ℝ≥0),
    uniform (pair A B) → normal x → supported A x →
      supported B y → supported B z →
        box (box (s • x) y) (box (t • x) z) =
          box ((s + t) • x) (box y z)
  project : {α : Type} → (Ω → α) → X → X
  project_fibers : ∀ {α β : Type} {A : Ω → α} {B : Ω → β} (x : X),
    Determined A B → Determined B A → project A x = project B x
  project_fixed : ∀ {α : Type} (g : Ω → Ω) (A : Ω → α) (x : X),
    symmetry g → A ∘ g = A → project A (act g x) = project A x
  project_split : ∀ {α β γ δ : Type}
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {D : Ω → δ} {x y z : X},
    uniform (pair A (pair B (pair C D))) →
      normal x → supported A x → normal y → supported B y →
      supported (pair C D) z →
        project (pair A C) (box x (box y z)) = box x (project C z)

namespace Model

variable (M : Model Ω X)

-- Project 11 · P.M40101 · lines 11–13
theorem relabel {α β : Type} {A : Ω → α} (h : M.uniform A)
    (f : α → β) (g : β → α)
    (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) :
    M.uniform (fun ω => f (A ω)) :=
  M.uniform_map f (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩) h

theorem uniform_swap {α β : Type} {A : Ω → α} {B : Ω → β}
    (h : M.uniform (pair A B)) : M.uniform (pair B A) := by
  exact M.relabel h Prod.swap Prod.swap
    (fun x => by cases x; rfl) (fun x => by cases x; rfl)

theorem uniform_sum_pair {α : Type} [AddCommGroup α] {A B : Ω → α}
    (h : M.uniform (pair A B)) :
    M.uniform (pair (fun ω => A ω + B ω) B) := by
  exact M.relabel h (fun x => (x.1 + x.2, x.2))
    (fun y => (y.1 - y.2, y.2))
    (fun x => by simp) (fun y => by simp)

theorem uniform_sum {α : Type} [AddCommGroup α] {A B : Ω → α}
    (h : M.uniform (pair A B)) :
    M.uniform (fun ω => A ω + B ω) :=
  M.uniform_left (M.uniform_sum_pair h)

/-- Equivariance on uniform inputs. -/
def Equivariant {α : Type} (x : (Ω → α) → X) : Prop :=
  ∀ g E, M.symmetry g → M.uniform E → M.act g (x E) = x (E ∘ g)

/-- Normality and equivariance on uniform inputs. -/
structure Regular {α : Type} (x : (Ω → α) → X) : Prop where
  eqv : M.Equivariant x
  normal : ∀ E, M.uniform E → M.normal (x E)

/-- The comparison relation obtained by adjoining the second input. -/
def Le {α : Type} [AddCommGroup α] (x y : (Ω → α) → X) : Prop :=
  ∀ E E', M.uniform (pair E E') →
    M.box (x (fun ω => E ω + E' ω)) (y E') = M.box (x E) (y E')

-- Project 11 · P.M93595 · lines 11–13
theorem regular_congr {α : Type} {x y : (Ω → α) → X}
    (h : ∀ E, M.uniform E → x E = y E) (hy : M.Regular y) :
    M.Regular x where
  eqv g E hg hE := by
    rw [h E hE, h _ (M.uniform_symmetry g E hg hE), hy.eqv g E hg hE]
  normal E hE := by
    rw [h E hE]
    exact hy.normal E hE

-- Project 11 · P.M93595 · lines 15–16
theorem le_congr_left {α : Type} [AddCommGroup α] {x y z : (Ω → α) → X}
    (h : ∀ E, M.uniform E → x E = y E) (hy : M.Le y z) :
    M.Le x z := by
  intro E E' hE
  rw [h _ (M.uniform_sum hE), h E (M.uniform_left hE)]
  exact hy E E' hE

theorem equivariant_smul {α : Type} {x : (Ω → α) → X}
    (hx : M.Equivariant x) (c : ℝ≥0) :
    M.Equivariant (fun E => c • x E) := by
  intro g E hg hE
  rw [M.act_smul g c _ hg, hx g E hg hE]

-- Project 11 · P.M93595 · lines 18–20
theorem regular_smul {α : Type} {x : (Ω → α) → X}
    (hx : M.Regular x) (c : ℝ≥0) :
    M.Regular (fun E => c • x E) where
  eqv := M.equivariant_smul hx.eqv c
  normal E hE := M.normal_smul c (hx.normal E hE)

/-- A family supported by its input on the uniform locus. -/
def Carried {α : Type} (x : (Ω → α) → X) : Prop :=
  ∀ E, M.uniform E → M.supported E (x E)

/-- The joint conditions needed for commutation. -/
structure Admissible {α : Type} (x : (Ω → α) → X) : Prop where
  eqv : M.Equivariant x
  carried : M.Carried x

/-- Select an independent copy on the uniform locus. -/
def copy {α : Type} (E : Ω → α) : Ω → α := by
  classical
  exact if h : M.uniform E then (M.independent_copy E h).choose else E

theorem uniform_copy {α : Type} {E : Ω → α} (hE : M.uniform E) :
    M.uniform (pair E (M.copy E)) := by
  classical
  unfold copy
  rw [dif_pos hE]
  exact (M.independent_copy E hE).choose_spec

/-- Project the box of an independent sample and the scaled reference
at the sum of the two samples. -/
def average {α : Type} [AddCommGroup α] (l : ℝ≥0)
    (q : (Ω → α) → X) (E : Ω → α) : X :=
  M.project E
    (M.box (q (M.copy E))
      (l • M.reference (fun ω => E ω + M.copy E ω)))

-- Project 11 · P.M40101 · lines 111–115
theorem average_eq {α : Type} [AddCommGroup α] {q : (Ω → α) → X}
    (hq : M.Equivariant q) (l : ℝ≥0) {E E' : Ω → α}
    (h : M.uniform (pair E E')) :
    M.average l q E =
      M.project E (M.box (q E') (l • M.reference (fun ω => E ω + E' ω))) := by
  have hc := M.uniform_copy (M.uniform_left h)
  obtain ⟨g, hg, hfix, hcopy⟩ := M.copy_symmetry E (M.copy E) E' hc h
  have hsum :
      (fun ω => E ω + M.copy E ω) ∘ g = (fun ω => E ω + E' ω) := by
    funext ω
    exact congrArg₂ (· + ·) (congrFun hfix ω) (congrFun hcopy ω)
  unfold average
  rw [← M.project_fixed g E _ hg hfix, M.act_box g _ _ hg,
    hq g _ hg (M.uniform_right hc), M.act_smul g l _ hg,
    M.reference_act g _ hg (M.uniform_sum hc), hcopy, hsum]

end Model

/-! ## The concrete pre-operator -/

abbrev Family (Ω X : Type) (p j : ℕ) :=
  (Ω → ZMod (p ^ j)) → X

namespace Model

variable (M : Model Ω X) {p : ℕ} [NeZero p] {j : ℕ}

/-- Adjoin the scaled reference for the least significant digit to the
family evaluated on the remaining digits. -/
def pre (c : ℝ≥0) (x : Family Ω X p j) : Family Ω X p (j + 1) :=
  fun E =>
    M.box (c • M.reference (Radix.digit p j ∘ E))
      (x (Radix.tail p j ∘ E))

/-- The unscaled one-level extension. -/
def extend (x : Family Ω X p j) : Family Ω X p (j + 1) :=
  fun E =>
    M.box (M.reference (Radix.digit p j ∘ E))
      (x (Radix.tail p j ∘ E))

-- Project 11 · P.M93595 · lines 22–23
theorem pre_one (x : Family Ω X p j) :
    M.pre 1 x = M.extend x := by
  funext E
  simp only [pre, extend, one_smul]

-- Project 11 · P.M93595 · lines 25–26
theorem pre_smul (c : ℝ≥0) (x : Family Ω X p j) :
    M.pre c (fun E => c • x E) = (fun E => c • M.extend x E) := by
  funext E
  simp only [pre, extend, M.box_smul]

/-- Simultaneous scaling of the coefficient and the input commutes
with the pre-operator. -/
theorem smul_pre (c R : ℝ≥0) (x : Family Ω X p j) :
    (fun E => c • M.pre R x E) =
      M.pre (c * R) (fun E => c • x E) := by
  funext E
  simp only [pre, ← M.box_smul, smul_smul]

theorem uniform_radix {E : Ω → ZMod (p ^ (j + 1))} (hE : M.uniform E) :
    M.uniform (pair (Radix.digit p j ∘ E) (Radix.tail p j ∘ E)) :=
  M.uniform_map (Radix.split p j) (Radix.split p j).bijective hE

theorem pre_congr {x y : Family Ω X p j} (c : ℝ≥0)
    (h : ∀ E, M.uniform E → x E = y E)
    (E : Ω → ZMod (p ^ (j + 1))) (hE : M.uniform E) :
    M.pre c x E = M.pre c y E := by
  unfold pre
  rw [h _ (M.uniform_right (M.uniform_radix hE))]

-- Project 11 · P.M40101 · lines 62–70
theorem pre_equivariant {q : Family Ω X p j}
    (hq : M.Equivariant q) (R : ℝ≥0) :
    M.Equivariant (M.pre R q) := by
  intro g E hg hE
  have hu := M.uniform_radix hE
  unfold pre
  rw [M.act_box g _ _ hg, M.act_smul g R _ hg,
    M.reference_act g _ hg (M.uniform_left hu),
    hq g _ hg (M.uniform_right hu)]
  rfl

/-! ## Uniform changes of variables -/

-- Project 11 · P.M40101 · lines 22–27
theorem uniform_four {E E' : Ω → ZMod (p ^ (j + 1))}
    (h : M.uniform (pair E E')) :
    M.uniform
      (pair (pair (Radix.digit p j ∘ E) (Radix.digit p j ∘ E'))
        (pair (Radix.tail p j ∘ E) (Radix.tail p j ∘ E'))) := by
  let e := (Radix.split p j).prodCongr (Radix.split p j)
  let f := Equiv.prodProdProdComm (ZMod p) (ZMod (p ^ j))
    (ZMod p) (ZMod (p ^ j))
  exact M.uniform_map (e.trans f) (e.trans f).bijective h

section Changes

variable {α β : Type} [AddCommGroup β]
variable {N N' : Ω → α} {L L' : Ω → β}

-- Project 11 · P.M40101 · lines 33–34
theorem uniform_first_sum
    (h : M.uniform (pair (pair N N') (pair L L'))) :
    M.uniform (pair N (pair N' (pair L' (fun ω => L ω + L' ω)))) := by
  exact M.relabel h
    (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1)))
    (fun x => by simp) (fun y => by simp)

-- Project 11 · P.M40101 · lines 35–36
theorem uniform_second_sum
    (h : M.uniform (pair (pair N N') (pair L L'))) :
    M.uniform (pair N' (pair N (pair (fun ω => L ω + L' ω) L'))) := by
  exact M.relabel h
    (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2)))
    (fun x => by simp) (fun y => by simp)

-- Project 11 · P.M40101 · lines 37–38
theorem uniform_nested
    (h : M.uniform (pair (pair N N') (pair L L'))) :
    M.uniform (pair N (pair N' (pair L L'))) := by
  exact M.relabel h
    (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2))
    (fun x => by simp) (fun y => by simp)

end Changes

/-- Marginalize the last coordinate of a uniform triple. -/
theorem uniform_drop_last {α β γ : Type}
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (h : M.uniform (pair A (pair B C))) :
    M.uniform (pair A B) := by
  have h' : M.uniform (pair (pair A B) C) :=
    M.relabel h
      (fun x => ((x.1, x.2.1), x.2.2))
      (fun y => (y.1.1, (y.1.2, y.2)))
      (fun x => by simp) (fun y => by simp)
  exact M.uniform_left h'

/-- Discard the middle coordinate of a uniform triple. -/
theorem uniform_drop_middle {α β γ : Type}
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (h : M.uniform (pair A (pair B C))) :
    M.uniform (pair A C) := by
  have h' : M.uniform (pair (pair A C) B) :=
    M.relabel h
      (fun x => ((x.1, x.2.2), x.2.1))
      (fun y => (y.1.1, (y.2, y.1.2)))
      (fun x => by simp) (fun y => by simp)
  exact M.uniform_left h'

/-- Retain the first three coordinates of a uniform quadruple. -/
theorem uniform_drop_fourth {α β γ δ : Type}
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {D : Ω → δ}
    (h : M.uniform (pair A (pair B (pair C D)))) :
    M.uniform (pair A (pair B C)) := by
  have h' : M.uniform (pair (pair A (pair B C)) D) :=
    M.relabel h
      (fun x => ((x.1, (x.2.1, x.2.2.1)), x.2.2.2))
      (fun y => (y.1.1, (y.1.2.1, (y.1.2.2, y.2))))
      (fun x => by simp) (fun y => by simp)
  exact M.uniform_left h'

-- Project 11 · P.M40101 · lines 47–60, 88–93
theorem reference_sum_split {E E' : Ω → ZMod (p ^ (j + 1))}
    (h : M.uniform (pair E E')) (l : ℝ≥0) :
    M.box (l • M.reference (Radix.digit p j ∘ E'))
      (l • M.reference (fun ω => E ω + E' ω)) =
    M.box (l • M.reference (Radix.digit p j ∘ E'))
      (M.box (l • M.reference (Radix.digit p j ∘ E))
        (l • M.reference
          (fun ω => Radix.tail p j (E ω) + Radix.tail p j (E' ω)))) := by
  let N := Radix.digit p j ∘ E
  let N' := Radix.digit p j ∘ E'
  let S := fun ω => Radix.tail p j (E ω) + Radix.tail p j (E' ω)
  let T := fun ω => E ω + E' ω
  have hB : M.uniform (pair N' (pair N S)) :=
    M.uniform_drop_fourth (M.uniform_second_sum (M.uniform_four h))
  have hNS : M.uniform (pair N S) := M.uniform_right hB
  have hT : M.uniform (pair T E') := M.uniform_sum_pair h
  have hT' : M.uniform (pair T N') := by
    have hu : M.uniform
        (pair T (pair (Radix.digit p j ∘ E') (Radix.tail p j ∘ E'))) := by
      let e := (Equiv.refl (ZMod (p ^ (j + 1)))).prodCongr (Radix.split p j)
      exact M.uniform_map e e.bijective hT
    exact M.uniform_drop_last hu
  have hNT : M.uniform (pair N' T) := M.uniform_swap hT'
  have hf : M.reference (pair N' T) = M.reference (pair N' (pair N S)) := by
    apply M.reference_fibers
    · intro ω ω' he
      exact (Radix.sum_fiber_iff j (E ω) (E' ω) (E ω') (E' ω')).2 he
    · intro ω ω' he
      exact (Radix.sum_fiber_iff j (E ω) (E' ω) (E ω') (E' ω')).1 he
  change M.box (l • M.reference N') (l • M.reference T) =
    M.box (l • M.reference N') (M.box (l • M.reference N) (l • M.reference S))
  rw [M.box_smul, M.box_smul, M.box_smul, ← M.reference_pair hNT,
    hf, M.reference_pair hB, M.reference_pair hNS]

/-! ## The box calculation -/

-- Project 11 · P.M40101 · lines 71–105
private theorem box_calculation
    {α β γ δ ε : Type}
    {N : Ω → α} {N' : Ω → β} {L' : Ω → γ} {S : Ω → δ}
    {E' : Ω → ε} {T : Ω → ε}
    {Q : X} (l s : ℝ≥0)
    (hA : M.uniform (pair N (pair N' (pair L' S))))
    (hT : M.uniform (pair T E'))
    (hd : Determined N' E') (ht : Determined L' E')
    (hQ : M.supported L' Q)
    (hsplit : M.box (l • M.reference N') (l • M.reference T) =
      M.box (l • M.reference N')
        (M.box (l • M.reference N) (l • M.reference S))) :
    M.box (M.box ((s + l) • M.reference N') Q) (l • M.reference T) =
      M.box (l • M.reference N)
        (M.box ((s + l) • M.reference N')
          (M.box Q (l • M.reference S))) := by
  have hN := M.uniform_left hA
  have hRest := M.uniform_right hA
  have hN' := M.uniform_left hRest
  have hLS := M.uniform_right hRest
  have hS := M.uniform_right hLS
  have hT₀ := M.uniform_left hT
  have ha := M.reference_normal hN'
  have fa := M.reference_supported hN'
  have nb := M.normal_smul l (M.reference_normal hN)
  have fb := M.support_smul l (M.reference_supported hN)
  have fc := M.support_smul l (M.reference_supported hS)
  have nf := M.normal_smul l (M.reference_normal hT₀)
  have ff := M.support_smul l (M.reference_supported hT₀)
  have fal := M.support_smul l fa
  have fas := M.support_smul s fa
  have hNL := M.uniform_drop_last hRest
  have hQ' := M.support_mono ht hQ
  have hal' := M.support_mono hd fal
  have has' := M.support_mono hd fas
  have hQa := M.support_box hQ' has'
  have d₁ : Determined S (pair N' (pair L' S)) :=
    fun _ _ e => congrArg (fun x => x.2.2) e
  have d₂ : Determined N' (pair N' (pair L' S)) :=
    determined_left _ _
  have d₃ : Determined L' (pair N' (pair L' S)) :=
    fun _ _ e => congrArg (fun x => x.2.1) e
  have fc' := M.support_mono d₁ fc
  have fal' := M.support_mono d₂ fal
  have fas' := M.support_mono d₂ fas
  have fQ' := M.support_mono d₃ hQ
  have hca := M.support_box fc' fal'
  have hqa := M.support_box fQ' fas'
  have hprod := M.box_ray_exchange l s hRest ha fa
    (M.support_mono (determined_right L' S) fc)
    (M.support_mono (determined_left L' S) hQ)
  calc
    M.box (M.box ((s + l) • M.reference N') Q) (l • M.reference T) =
        M.box (M.box (M.box Q (s • M.reference N')) (l • M.reference N'))
          (l • M.reference T) := by
            rw [M.box_comm ((s + l) • M.reference N') Q,
              M.box_ray_add s l hNL ha fa hQ]
    _ = M.box (M.box Q (s • M.reference N'))
          (M.box (l • M.reference N') (l • M.reference T)) := by
            rw [M.box_comm _ (l • M.reference T),
              M.box_comm (M.box Q (s • M.reference N')) (l • M.reference N'),
              ← M.box_rotate hT nf ff hal' hQa,
              M.box_comm (l • M.reference T) (l • M.reference N')]
    _ = M.box (M.box Q (s • M.reference N'))
          (M.box (l • M.reference N')
            (M.box (l • M.reference N) (l • M.reference S))) := by
              rw [hsplit]
    _ = M.box (M.box Q (s • M.reference N'))
          (M.box (l • M.reference N)
            (M.box (l • M.reference S) (l • M.reference N'))) := by
              rw [M.box_rotate hA nb fb fc' fal']
    _ = M.box (l • M.reference N)
          (M.box (M.box (l • M.reference S) (l • M.reference N'))
            (M.box Q (s • M.reference N'))) := by
              rw [M.box_rotate hA nb fb hca hqa]
    _ = M.box (l • M.reference N)
          (M.box ((s + l) • M.reference N')
            (M.box Q (l • M.reference S))) := by
              rw [M.box_comm (l • M.reference S) (l • M.reference N'),
                M.box_comm Q (s • M.reference N'), hprod, add_comm l s,
                M.box_comm (l • M.reference S) Q]

-- Project 11 · P.M40101 · lines 20–115
/-- Averaging a radially scaled pre-extension commutes with extension
at the averaging scale, provided that the latter is at most `ρ * R`. -/
theorem commute_pre_and_scaling (l R ρ : ℝ≥0) (q : Family Ω X p j)
    (hl : l ≤ ρ * R) (hq : M.Admissible q)
    (E : Ω → ZMod (p ^ (j + 1))) (hE : M.uniform E) :
    M.average l (fun A => ρ • M.pre R q A) E =
      M.pre l (M.average l (fun A => ρ • q A)) E := by
  obtain ⟨E', hu⟩ := M.independent_copy E hE
  let N := Radix.digit p j ∘ E
  let N' := Radix.digit p j ∘ E'
  let L := Radix.tail p j ∘ E
  let L' := Radix.tail p j ∘ E'
  let S := fun ω => L ω + L' ω
  let T := fun ω => E ω + E' ω
  let Q := ρ • q L'
  have hfour : M.uniform (pair (pair N N') (pair L L')) :=
    M.uniform_four hu
  have hA : M.uniform (pair N (pair N' (pair L' S))) :=
    M.uniform_first_sum hfour
  have hC : M.uniform (pair N (pair N' (pair L L'))) :=
    M.uniform_nested hfour
  have hN := M.uniform_left hA
  have hN' := M.uniform_left (M.uniform_right hA)
  have hL'S := M.uniform_right (M.uniform_right hA)
  have hL' := M.uniform_left hL'S
  have hS := M.uniform_right hL'S
  have hLL' : M.uniform (pair L L') := M.uniform_right hfour
  have hT : M.uniform (pair T E') := M.uniform_sum_pair hu
  have hd : Determined N' E' :=
    fun _ _ e => congrArg (Radix.digit p j) e
  have ht : Determined L' E' :=
    fun _ _ e => congrArg (Radix.tail p j) e
  have fQ : M.supported L' Q :=
    M.support_smul ρ (hq.carried L' hL')
  have fS := M.support_smul l (M.reference_supported hS)
  have dS : Determined S (pair L L') := by
    intro ω ω' e
    exact congrArg₂ (· + ·) (congrArg Prod.fst e) (congrArg Prod.snd e)
  have fU : M.supported (pair L L') (M.box Q (l • M.reference S)) :=
    M.support_box (M.support_mono (determined_right L L') fQ)
      (M.support_mono dS fS)
  have hsplit :
      M.box (l • M.reference N') (l • M.reference T) =
        M.box (l • M.reference N')
          (M.box (l • M.reference N) (l • M.reference S)) :=
    M.reference_sum_split hu l
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R :=
    ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  have key :
      M.box (ρ • M.pre R q E') (l • M.reference T) =
        M.box (l • M.reference N)
          (M.box ((ρ * R) • M.reference N')
            (M.box Q (l • M.reference S))) := by
    change M.box (ρ • M.box (R • M.reference N') (q L')) (l • M.reference T) =
      M.box (l • M.reference N)
        (M.box ((ρ * R) • M.reference N') (M.box Q (l • M.reference S)))
    rw [← M.box_smul, smul_smul, ← hs]
    exact M.box_calculation l s hA hT hd ht fQ hsplit
  have dE : Determined E (pair N L) := by
    intro ω ω' e
    exact (Radix.split p j).injective e
  have dNL : Determined (pair N L) E := by
    intro ω ω' e
    exact congrArg (Radix.split p j) e
  have eqv := M.equivariant_smul hq.eqv ρ
  have eqvPre := M.equivariant_smul (M.pre_equivariant hq.eqv R) ρ
  calc
    M.average l (fun A => ρ • M.pre R q A) E =
        M.project E (M.box (ρ • M.pre R q E') (l • M.reference T)) :=
      M.average_eq eqvPre l hu
    _ = M.project (pair N L)
          (M.box (l • M.reference N)
            (M.box ((ρ * R) • M.reference N')
              (M.box Q (l • M.reference S)))) := by
                rw [key, M.project_fibers _ dE dNL]
    _ = M.box (l • M.reference N)
          (M.project L (M.box Q (l • M.reference S))) :=
      M.project_split hC
        (M.normal_smul l (M.reference_normal hN))
        (M.support_smul l (M.reference_supported hN))
        (M.normal_smul (ρ * R) (M.reference_normal hN'))
        (M.support_smul (ρ * R) (M.reference_supported hN')) fU
    _ = M.pre l (M.average l (fun A => ρ • q A)) E := by
      change M.box (l • M.reference N)
          (M.project L (M.box (ρ • q L') (l • M.reference S))) =
        M.box (l • M.reference N) (M.average l (fun A => ρ • q A) L)
      rw [M.average_eq eqv l hLL']

/-! ## Iterated extensions -/

/-- A sequence of families, one at each radix level. -/
abbrev Levels (Ω X : Type) (p : ℕ) :=
  (j : ℕ) → Family Ω X p j

/-- Extend diagonally until either index reaches zero. -/
def iterate (seed : Levels Ω X p) : (i j : ℕ) → Family Ω X p j
  | 0, j => seed j
  | _ + 1, 0 => seed 0
  | i + 1, j + 1 => M.extend (iterate seed i j)

theorem iterate_zero (seed : Levels Ω X p) (j : ℕ) :
    M.iterate seed 0 j = seed j := by
  rfl

theorem iterate_level_zero (seed : Levels Ω X p) (i : ℕ) :
    M.iterate seed i 0 = seed 0 := by
  cases i <;> rfl

-- Project 11 · P.M93595 · lines 28–30
theorem iterate_succ (seed : Levels Ω X p) (i j : ℕ) :
    M.iterate seed (i + 1) (j + 1) = M.extend (M.iterate seed i j) := by
  rfl

/-- The one-step propagation assumptions for regular families bounded
by a scaled reference family. -/
structure Propagation (M : Model Ω X) (p : ℕ) [NeZero p] : Prop where
  step : ∀ {j : ℕ} {x : Family Ω X p j} {c : ℝ≥0},
    M.Regular x →
    M.Le x (fun E => c • M.reference E) →
      M.Regular (M.pre c x) ∧
      M.Le (M.pre c x) (fun E => c • M.reference E) ∧
      ∀ y : Family Ω X p j, M.Regular y → M.Le x y →
        M.Le (M.pre c x) (M.pre c y)

-- Project 11 · P.M93595 · lines 32–41
/-- Every diagonal iterate remains regular and bounded by the reference
family if the initial families have these properties. -/
theorem iterate_regular_le (step : M.Propagation p)
    (seed : Levels Ω X p)
    (initial : ∀ j, M.Regular (seed j) ∧ M.Le (seed j) M.reference)
    (i j : ℕ) :
    M.Regular (M.iterate seed i j) ∧ M.Le (M.iterate seed i j) M.reference := by
  induction i generalizing j with
  | zero =>
      exact initial j
  | succ i ih =>
      cases j with
      | zero =>
          exact initial 0
      | succ j =>
          obtain ⟨hn, hle⟩ := ih j
          have h := step.step (c := 1) hn (by simpa only [one_smul] using hle)
          rw [M.iterate_succ]
          simpa only [M.pre_one, one_smul] using And.intro h.1 h.2.1

/-- The assumptions used to propagate the auxiliary family in the
iteration argument. `Good` records the external one-step estimates. -/
structure IterationData (M : Model Ω X) (p : ℕ) [NeZero p]
    (seed : Levels Ω X p) (l R ρ : ℝ≥0)
    (Good : (j : ℕ) → Family Ω X p j → Prop) : Prop where
  propagation : M.Propagation p
  scale_le : l ≤ ρ * R
  initial_regular : ∀ j, M.Regular (seed j) ∧ M.Le (seed j) M.reference
  initial_good : ∀ j, Good j (seed j)
  initial_average : ∀ j,
    M.Regular (M.average l (fun E => ρ • seed j E)) ∧
      M.Le (M.average l (fun E => ρ • seed j E)) (fun E => l • seed j E)
  good_step : ∀ {j : ℕ} {q : Family Ω X p j},
    Good j q → Good (j + 1) (M.pre R q)
  good_admissible : ∀ {j : ℕ} {q : Family Ω X p j},
    Good j q → M.Admissible q
  average_bound : ∀ {j : ℕ} {q : Family Ω X p j},
    Good j q →
      M.Le (M.average l (fun E => ρ • q E)) (fun E => l • M.reference E)

-- Project 11 · P.M93595 · lines 45–60
/-- Iterate the pre-operator while preserving the auxiliary estimates.

The conclusion compares the averaged, radially scaled witness with
the scaled diagonal iterate of the original family. -/
theorem iterate_pre (seed : Levels Ω X p) (l R ρ : ℝ≥0)
    (Good : (j : ℕ) → Family Ω X p j → Prop)
    (data : M.IterationData p seed l R ρ Good)
    (i j : ℕ) (hij : i ≤ j) :
    ∃ q : Family Ω X p j,
      Good j q ∧
      M.Regular (M.average l (fun E => ρ • q E)) ∧
      M.Le (M.average l (fun E => ρ • q E))
        (fun E => l • M.iterate seed i j E) := by
  induction i generalizing j with
  | zero =>
      exact ⟨seed j, data.initial_good j, (data.initial_average j).1,
        (data.initial_average j).2⟩
  | succ i ih =>
      cases j with
      | zero =>
          exact False.elim (Nat.not_succ_le_zero i hij)
      | succ j =>
          obtain ⟨q, hq, hm, hle⟩ := ih j (Nat.le_of_succ_le_succ hij)
          refine ⟨M.pre R q, data.good_step hq, ?_⟩
          have eq := M.commute_pre_and_scaling l R ρ q data.scale_le
            (data.good_admissible hq)
          have hu := M.iterate_regular_le data.propagation seed
            data.initial_regular i j
          have h := data.propagation.step hm (data.average_bound hq)
          refine ⟨M.regular_congr eq h.1, M.le_congr_left eq ?_⟩
          have hnext := h.2.2 _ (M.regular_smul hu.1 l) hle
          rw [M.pre_smul] at hnext
          rw [M.iterate_succ]
          exact hnext

end Model

end PreScaling

end RationalAbcReading.Lifts
