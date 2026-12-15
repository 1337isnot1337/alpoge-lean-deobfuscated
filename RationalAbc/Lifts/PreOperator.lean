import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# Base-p digits and the pre-shift operator

The digit equivalence separates the least significant digit from the
remaining digits. Truncation commutes with this decomposition.

`DigitSplitModel` records the distribution and reference-map laws.
The digit arithmetic and the operator identities are independent of
the choice of probability space.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

section Digits

variable {p j : ℕ}

-- Project 11 · P.M02440 · lines 11–18
-- Project 11 · P.M93734 · lines 17–19
/-- The least significant base-`p` digit. -/
def lowDigit (x : ZMod (p ^ (j + 1))) : ZMod p :=
  (x.val : ZMod p)

/-- Remove the least significant base-`p` digit. -/
def highDigits (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) :=
  ((x.val / p : ℕ) : ZMod (p ^ j))

-- Project 11 · P.M98555 · lines 17–21
/-- Remove the most significant digit by reduction modulo `p ^ j`. -/
def projMod (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) :=
  (x.val : ZMod (p ^ j))

/-- Assemble a residue from its least significant digit and its tail. -/
def joinDigits (a : ZMod p) (b : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) :=
  ((a.val + p * b.val : ℕ) : ZMod (p ^ (j + 1)))

variable [NeZero p]

private theorem digitBase_pos (p : ℕ) [NeZero p] : 0 < p :=
  Nat.pos_of_ne_zero (NeZero.ne p)

private theorem quotient_lt (x : ZMod (p ^ (j + 1))) :
    x.val / p < p ^ j := by
  apply (Nat.div_lt_iff_lt_mul (digitBase_pos p)).2
  simpa only [pow_succ] using x.val_lt

private theorem joined_lt (a : ZMod p) (b : ZMod (p ^ j)) :
    a.val + p * b.val < p ^ (j + 1) := by
  calc
    a.val + p * b.val < p + p * b.val :=
      Nat.add_lt_add_right a.val_lt _
    _ = p * (b.val + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ p * p ^ j :=
      Nat.mul_le_mul_left p (Nat.succ_le_of_lt b.val_lt)
    _ = p ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]

omit [NeZero p] in
@[simp]
theorem val_lowDigit (x : ZMod (p ^ (j + 1))) :
    (lowDigit x).val = x.val % p := by
  unfold lowDigit
  rw [ZMod.val_natCast]

@[simp]
theorem val_highDigits (x : ZMod (p ^ (j + 1))) :
    (highDigits x).val = x.val / p := by
  unfold highDigits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (quotient_lt x)]

omit [NeZero p] in
@[simp]
theorem val_projMod (x : ZMod (p ^ (j + 1))) :
    (projMod x).val = x.val % p ^ j := by
  unfold projMod
  rw [ZMod.val_natCast]

@[simp]
theorem val_joinDigits (a : ZMod p) (b : ZMod (p ^ j)) :
    (joinDigits a b).val = a.val + p * b.val := by
  unfold joinDigits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (joined_lt a b)]

-- Project 11 · P.M02440 · lines 11–18
@[simp]
theorem joinDigits_low_high (x : ZMod (p ^ (j + 1))) :
    joinDigits (lowDigit x) (highDigits x) = x := by
  unfold joinDigits
  rw [val_lowDigit, val_highDigits, Nat.mod_add_div,
    ZMod.natCast_zmod_val]

@[simp]
theorem lowDigit_joinDigits (a : ZMod p) (b : ZMod (p ^ j)) :
    lowDigit (joinDigits a b) = a := by
  unfold lowDigit
  rw [val_joinDigits, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

@[simp]
theorem highDigits_joinDigits (a : ZMod p) (b : ZMod (p ^ j)) :
    highDigits (joinDigits a b) = b := by
  unfold highDigits
  rw [val_joinDigits, Nat.add_mul_div_left _ _ (digitBase_pos p),
    Nat.div_eq_of_lt a.val_lt, zero_add, ZMod.natCast_zmod_val]

-- Project 11 · P.M02440 · lines 11–18
-- Project 11 · P.M93734 · lines 17–19
/-- The base-`p` digit decomposition, with its explicit inverse. -/
def digitEquiv (p j : ℕ) [NeZero p] :
    ZMod (p ^ (j + 1)) ≃ ZMod p × ZMod (p ^ j) where
  toFun x := (lowDigit x, highDigits x)
  invFun d := joinDigits d.1 d.2
  left_inv := joinDigits_low_high
  right_inv d := by
    rcases d with ⟨a, b⟩
    exact Prod.ext (lowDigit_joinDigits a b) (highDigits_joinDigits a b)

@[simp]
theorem digitEquiv_apply (x : ZMod (p ^ (j + 1))) :
    digitEquiv p j x = (lowDigit x, highDigits x) :=
  rfl

@[simp]
theorem digitEquiv_symm_apply (d : ZMod p × ZMod (p ^ j)) :
    (digitEquiv p j).symm d = joinDigits d.1 d.2 :=
  rfl

-- Project 11 · P.M98555 · lines 18–20
/-- Reduction modulo `p * m` retains the low digit and reduces the tail. -/
private theorem mod_digit_decomposition (n p m : ℕ) (hp : 0 < p)
    (hm : 0 < m) :
    n % (p * m) = n % p + p * (n / p % m) := by
  have hlt : n % p + p * (n / p % m) < p * m := by
    calc
      n % p + p * (n / p % m) < p + p * (n / p % m) :=
        Nat.add_lt_add_right (Nat.mod_lt n hp) _
      _ = p * (n / p % m + 1) := by
        rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ p * m :=
        Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt _ hm))
  have hdecomp :
      n = n % p + p * (n / p % m) + p * m * (n / p / m) := by
    calc
      n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
      _ = n % p + p * (n / p % m + m * (n / p / m)) :=
        congrArg (fun q => n % p + p * q) (Nat.mod_add_div (n / p) m).symm
      _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  calc
    n % (p * m) =
        (n % p + p * (n / p % m) + p * m * (n / p / m)) % (p * m) :=
      congrArg (fun q => q % (p * m)) hdecomp
    _ = _ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

-- Project 11 · P.M98555 · lines 18–18
@[simp]
theorem lowDigit_projMod (x : ZMod (p ^ (j + 1 + 1))) :
    lowDigit (projMod x) = lowDigit x := by
  unfold lowDigit
  rw [val_projMod, pow_succ' p j,
    mod_digit_decomposition _ _ _ (digitBase_pos p)
      (pow_pos (digitBase_pos p) j),
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have h := ZMod.natCast_zmod_val (x.val : ZMod p)
  rw [ZMod.val_natCast] at h
  exact h

-- Project 11 · P.M98555 · lines 19–20
@[simp]
theorem highDigits_projMod (x : ZMod (p ^ (j + 1 + 1))) :
    highDigits (projMod x) = projMod (highDigits x) := by
  change (((projMod x).val / p : ℕ) : ZMod (p ^ j)) =
    ((highDigits x).val : ZMod (p ^ j))
  rw [val_projMod, val_highDigits, pow_succ' p j,
    mod_digit_decomposition _ _ _ (digitBase_pos p)
      (pow_pos (digitBase_pos p) j),
    Nat.add_mul_div_left _ _ (digitBase_pos p),
    Nat.div_eq_of_lt (Nat.mod_lt _ (digitBase_pos p)), zero_add]
  have h := ZMod.natCast_zmod_val ((x.val / p : ℕ) : ZMod (p ^ j))
  rw [ZMod.val_natCast] at h
  exact h

-- Project 11 · P.M76008 · lines 11–15
-- Project 11 · P.M98555 · lines 37–40
/-- Group the low digits and the tails of two residues separately. -/
def digitPairEquiv (p j : ℕ) [NeZero p] :
    (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) ≃
      (ZMod p × ZMod p) × (ZMod (p ^ j) × ZMod (p ^ j)) :=
  ((digitEquiv p j).prodCongr (digitEquiv p j)).trans
    (Equiv.prodProdProdComm _ _ _ _)

@[simp]
theorem digitPairEquiv_apply (x y : ZMod (p ^ (j + 1))) :
    digitPairEquiv p j (x, y) =
      ((lowDigit x, lowDigit y), (highDigits x, highDigits y)) :=
  rfl

end Digits

section Model

variable {Ω X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M02440 · lines 11–18
-- Project 11 · P.M93734 · lines 17–19
-- Project 11 · P.M76008 · lines 11–15
/--
The distribution and reference laws used by the pre-shift.

Uniformity is invariant under equivalences. A uniform pair has uniform,
independent coordinates. The reference of an independent pair is the
box sum of its coordinate references.

The scaled splitting law uses the same nonnegative scale on both
coordinates. At scale one it gives the ordinary reference splitting law.
-/
structure DigitSplitModel (Ω X : Type*) [MetricSpace X] [MetricCone X]
    [HadamardSpace X] where
  Uniform : {A : Type} → (Ω → A) → Prop
  Indep : {A B : Type} → (Ω → A) → (Ω → B) → Prop
  ref : {A : Type} → (Ω → A) → X
  uniform_equiv :
    ∀ {A B : Type} {L : Ω → A}, Uniform L → (e : A ≃ B) → Uniform (e ∘ L)
  uniform_prod :
    ∀ {A B : Type} {f : Ω → A} {g : Ω → B},
      Uniform (fun ω => (f ω, g ω)) →
        Uniform f ∧ Uniform g ∧ Indep f g
  ref_equiv :
    ∀ {A B : Type} (L : Ω → A) (e : A ≃ B), ref (e ∘ L) = ref L
  ref_zero :
    ∀ {A : Type} [Subsingleton A] (L : Ω → A), ref L = 0
  ref_split :
    ∀ {A B : Type} {f : Ω → A} {g : Ω → B}, Indep f g →
      ∀ c : ℝ≥0, c • ref (fun ω => (f ω, g ω)) = c • ref f ⊞₂ c • ref g

namespace DigitSplitModel

variable (M : DigitSplitModel Ω X)
variable {p j : ℕ} [NeZero p]

-- Project 11 · P.M02440 · lines 11–13
-- Project 11 · P.M93734 · lines 17–19
/-- The low digit and the tail of a uniform map are uniform and independent. -/
theorem uniform_digits {L : Ω → ZMod (p ^ (j + 1))} (hL : M.Uniform L) :
    M.Uniform (lowDigit ∘ L) ∧ M.Uniform (highDigits ∘ L) ∧
      M.Indep (lowDigit ∘ L) (highDigits ∘ L) :=
  M.uniform_prod (f := lowDigit ∘ L) (g := highDigits ∘ L)
    (M.uniform_equiv hL (digitEquiv p j))

-- Project 11 · P.M76008 · lines 11–15
-- Project 11 · P.M98555 · lines 37–40
/-- Joint uniformity separates the two low digits from the two tails. -/
theorem uniform_digit_pairs {L L' : Ω → ZMod (p ^ (j + 1))}
    (hL : M.Uniform (fun ω => (L ω, L' ω))) :
    M.Uniform (fun ω => (lowDigit (L ω), lowDigit (L' ω))) ∧
    M.Uniform (fun ω => (highDigits (L ω), highDigits (L' ω))) ∧
    M.Indep (fun ω => (lowDigit (L ω), lowDigit (L' ω)))
      (fun ω => (highDigits (L ω), highDigits (L' ω))) :=
  M.uniform_prod
    (f := fun ω => (lowDigit (L ω), lowDigit (L' ω)))
    (g := fun ω => (highDigits (L ω), highDigits (L' ω)))
    (M.uniform_equiv hL (digitPairEquiv p j))

-- Project 11 · P.M93734 · lines 33–40
/-- Split a scaled reference along the digit equivalence. -/
theorem scaled_ref_digits (c : ℝ≥0) {L : Ω → ZMod (p ^ (j + 1))}
    (hL : M.Uniform L) :
    c • M.ref L =
      c • M.ref (lowDigit ∘ L) ⊞₂ c • M.ref (highDigits ∘ L) := by
  calc
    c • M.ref L = c • M.ref (digitEquiv p j ∘ L) :=
      congrArg (fun z : X => c • z) (M.ref_equiv L (digitEquiv p j)).symm
    _ = _ := M.ref_split (M.uniform_digits hL).2.2 c

-- Project 11 · P.M02440 · lines 15–18
/-- The reference of a uniform map splits into its digit references. -/
theorem ref_digits {L : Ω → ZMod (p ^ (j + 1))} (hL : M.Uniform L) :
    M.ref L = M.ref (lowDigit ∘ L) ⊞₂ M.ref (highDigits ∘ L) := by
  simpa only [one_smul] using M.scaled_ref_digits 1 hL

end DigitSplitModel

end Model

section Operators

variable {Ω X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]
variable {p j : ℕ}

/-- A level-`j` operator evaluates maps with `j` base-`p` digits. -/
abbrev LevelOperator (Ω X : Type*) (p j : ℕ) :=
  (Ω → ZMod (p ^ j)) → X

-- Project 11 · P.M98555 · lines 12–13
/-- Lift an operator by discarding the most significant input digit. -/
def liftLevel (x : LevelOperator Ω X p j) : LevelOperator Ω X p (j + 1) :=
  fun L => x (projMod ∘ L)

-- Project 11 · P.M93734 · lines 21–27
-- Project 11 · P.M98555 · lines 15–21
/-- Prepend the scaled reference of the least significant digit. -/
def preShift (M : DigitSplitModel Ω X) (c : ℝ≥0)
    (x : LevelOperator Ω X p j) : LevelOperator Ω X p (j + 1) :=
  fun L => c • M.ref (lowDigit ∘ L) ⊞₂ x (highDigits ∘ L)

variable (M : DigitSplitModel Ω X) [NeZero p]

-- Project 11 · P.M98555 · lines 17–21
/-- Lifting commutes with the pre-shift at every nonnegative scale. -/
theorem liftLevel_preShift (c : ℝ≥0) (x : LevelOperator Ω X p j) :
    liftLevel (preShift M c x) = preShift M c (liftLevel x) := by
  funext L
  have low :
      lowDigit ∘ projMod ∘ L = lowDigit ∘ L :=
    funext fun ω => lowDigit_projMod (L ω)
  have high :
      highDigits ∘ projMod ∘ L = projMod ∘ highDigits ∘ L :=
    funext fun ω => highDigits_projMod (L ω)
  unfold liftLevel preShift
  rw [low, high]

-- Project 11 · P.M93734 · lines 33–40
/-- The pre-shift preserves the scaled reference on uniform inputs. -/
theorem preShift_ref (c : ℝ≥0) {L : Ω → ZMod (p ^ (j + 1))}
    (hL : M.Uniform L) :
    preShift M c (fun E : Ω → ZMod (p ^ j) => c • M.ref E) L =
      c • M.ref L :=
  (M.scaled_ref_digits c hL).symm

-- Project 11 · P.M02440 · lines 20–28
/-- Iterate the unit pre-shift from the zero operator at level zero. -/
def diagonal (M : DigitSplitModel Ω X) (p : ℕ) :
    (j : ℕ) → LevelOperator Ω X p j
  | 0 => fun _ => 0
  | j + 1 => preShift M 1 (diagonal M p j)

omit [NeZero p] in
@[simp]
theorem diagonal_zero (E : Ω → ZMod (p ^ 0)) :
    diagonal M p 0 E = 0 :=
  rfl

omit [NeZero p] in
theorem diagonal_succ (j : ℕ) :
    diagonal M p (j + 1) = preShift M 1 (diagonal M p j) :=
  rfl

-- Project 11 · P.M02440 · lines 20–32
/-- The `j`-fold unit pre-shift equals the reference on every uniform map. -/
theorem diagonal_identity (j : ℕ) (E : Ω → ZMod (p ^ j))
    (hE : M.Uniform E) :
    diagonal M p j E = M.ref E := by
  induction j with
  | zero =>
      have : Subsingleton (ZMod (p ^ 0)) :=
        ZMod.subsingleton_iff.2 (pow_zero p)
      exact (M.ref_zero E).symm
  | succ j ih =>
      have htail : M.Uniform (highDigits ∘ E) :=
        (M.uniform_digits hE).2.1
      change (1 : ℝ≥0) • M.ref (lowDigit ∘ E) ⊞₂
        diagonal M p j (highDigits ∘ E) = M.ref E
      rw [one_smul, ih (highDigits ∘ E) htail]
      exact (M.ref_digits hE).symm

end Operators

end RationalAbcReading.Lifts
