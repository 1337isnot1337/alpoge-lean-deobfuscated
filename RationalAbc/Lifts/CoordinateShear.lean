import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Coordinate shear bijections on `Fin (n + 1) → ZMod N`

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11,
`P.M23321`, lines 1–196.

Defines the elementary modular shear automorphisms on `Fin (n + 1) → ZMod N`,
proves bijectivity and surjectivity of the coordinate-drop map, and shows
that adjacent coordinate pairs remain independent of the remaining coordinates
under the shear.
-/

namespace RationalAbcReading.Lifts

noncomputable section

variable {n N : ℕ}

-- Project 11 · P.M23321 · lines 22–34
/-- Add an integer multiple of the next coordinate to the selected coordinate. -/
def coordinateShear (i : Fin n) (v : ℤ) (x : Fin (n + 1) → ZMod N) :
    Fin (n + 1) → ZMod N :=
  fun b => x b + if b = i.castSucc then (v : ZMod N) * x i.succ else 0

theorem coordinateShear_succ (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) :
    coordinateShear i v x i.succ = x i.succ := by
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  simp [coordinateShear, hs]

theorem coordinateShear_castSucc (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) :
    coordinateShear i v x i.castSucc = x i.castSucc + (v : ZMod N) * x i.succ := by
  simp [coordinateShear]

theorem coordinateShear_of_ne (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) {b : Fin (n + 1)} (hb : b ≠ i.castSucc) :
    coordinateShear i v x b = x b := by
  simp [coordinateShear, hb]

theorem coordinateShear_inverse (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) :
    coordinateShear i (-v) (coordinateShear i v x) = x := by
  funext b
  by_cases hb : b = i.castSucc
  · subst b
    rw [coordinateShear_castSucc, coordinateShear_castSucc, coordinateShear_succ,
      Int.cast_neg]
    ring
  · rw [coordinateShear_of_ne i (-v) _ hb, coordinateShear_of_ne i v _ hb]

-- Project 11 · P.M23321 · lines 24–34
/-- The full shear has inverse given by the negative coefficient. -/
def coordinateShearEquiv (i : Fin n) (v : ℤ) :
    (Fin (n + 1) → ZMod N) ≃ (Fin (n + 1) → ZMod N) where
  toFun := coordinateShear i v
  invFun := coordinateShear i (-v)
  left_inv := coordinateShear_inverse i v
  right_inv := fun x => by
    simpa only [neg_neg] using coordinateShear_inverse i (-v) x

theorem coordinateShear_bijective (i : Fin n) (v : ℤ) :
    Function.Bijective (coordinateShear (N := N) i v) :=
  (coordinateShearEquiv (N := N) i v).bijective

-- Project 11 · P.M23321 · lines 22–28
/-- Apply the shear, then retain the coordinates indexed by `Fin.castSucc`. -/
def coordinateShearDrop (i : Fin n) (v : ℤ) :
    (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
  AddMonoidHom.mk'
    (fun x a => if a = i then x a.castSucc + (v : ZMod N) * x i.succ
      else x a.castSucc)
    (fun x y => by
      funext a
      by_cases ha : a = i
      · simp only [ha, if_pos, Pi.add_apply]; ring
      · simp [ha])

theorem coordinateShearDrop_apply (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) (a : Fin n) :
    coordinateShearDrop i v x a = coordinateShear i v x a.castSucc := by
  by_cases ha : a = i
  · subst a
    simp [coordinateShearDrop, coordinateShear]
  · simp [coordinateShearDrop, coordinateShear, ha, Fin.castSucc_inj]

theorem coordinateShearDrop_self (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) :
    coordinateShearDrop i v x i = x i.castSucc + (v : ZMod N) * x i.succ := by
  rw [coordinateShearDrop_apply, coordinateShear_castSucc]

theorem coordinateShearDrop_of_ne (i : Fin n) (v : ℤ)
    (x : Fin (n + 1) → ZMod N) {a : Fin n} (ha : a ≠ i) :
    coordinateShearDrop i v x a = x a.castSucc := by
  simp [coordinateShearDrop, ha]

-- Project 11 · P.M23321 · lines 29–34
/-- Extend by zero and subtract the shear term at the selected coordinate. -/
def coordinateShearSection (i : Fin n) (v : ℤ) (u : Fin n → ZMod N) :
    Fin (n + 1) → ZMod N :=
  fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
    if b = i.castSucc then
      (v : ZMod N) * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ
    else 0

theorem coordinateShearSection_rightInverse (i : Fin n) (v : ℤ) :
    Function.RightInverse (coordinateShearSection (N := N) i v)
      (coordinateShearDrop i v) := by
  intro u
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  funext a
  by_cases ha : a = i
  · subst a
    simp [coordinateShearDrop, coordinateShearSection, hs]
  · simp [coordinateShearDrop, coordinateShearSection, ha, Fin.castSucc_inj]

theorem coordinateShearDrop_surjective (i : Fin n) (v : ℤ) :
    Function.Surjective (coordinateShearDrop (N := N) i v) := by
  intro u
  exact ⟨coordinateShearSection i v u, coordinateShearSection_rightInverse i v u⟩

variable {Ω Δ : Type*}

-- Project 11 · P.M23321 · lines 13–14
/-- Restrict a tuple-valued observation to a finite set of coordinates. -/
def coordinateRestriction (E : Ω → Fin (n + 1) → ZMod N)
    (T : Finset (Fin (n + 1))) : Ω → T → ZMod N :=
  fun ω b => E ω b

theorem coordinateRestriction_apply (E : Ω → Fin (n + 1) → ZMod N)
    (T : Finset (Fin (n + 1))) (ω : Ω) (b : T) :
    coordinateRestriction E T ω b = E ω b := rfl

theorem coordinateRestriction_surjective (T : Finset (Fin (n + 1))) :
    Function.Surjective
      (fun x : Fin (n + 1) → ZMod N => fun b : T => x b) := by
  intro u
  refine ⟨fun b => if h : b ∈ T then u ⟨b, h⟩ else 0, ?_⟩
  funext b
  simp [b.property]

-- Project 11 · P.M23321 · lines 16–20
theorem coordinateRestriction_pair_surjective
    {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Function.Surjective
      (fun x : Fin (n + 1) → ZMod N => (x b, fun t : T => x t)) := by
  rintro ⟨z, u⟩
  refine ⟨fun a => if a = b then z else if h : a ∈ T then u ⟨a, h⟩ else 0, ?_⟩
  apply Prod.ext
  · simp
  · funext t
    have ht : (t : Fin (n + 1)) ≠ b := fun e => hb (e ▸ t.property)
    simp [ht, t.property]

-- Project 11 · P.M23321 · lines 59–64
theorem castSucc_notMem_image {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) :
    a.castSucc ∉ T.image Fin.castSucc := by
  intro h
  obtain ⟨b, hb, e⟩ := Finset.mem_image.mp h
  exact ha ((Fin.castSucc_injective n e) ▸ hb)

theorem coordinateRestriction_castSucc_eq
    {E : Ω → Fin (n + 1) → ZMod N} {Z : Ω → Δ}
    {T : Finset (Fin n)} {b : Fin n} (hb : b ∈ T) {ω ω' : Ω}
    (h : (coordinateRestriction E (T.image Fin.castSucc) ω, Z ω) =
      (coordinateRestriction E (T.image Fin.castSucc) ω', Z ω')) :
    E ω b.castSucc = E ω' b.castSucc :=
  congrFun (congrArg Prod.fst h) ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩

theorem coordinateRestriction_aux_eq
    {E : Ω → Fin (n + 1) → ZMod N} {Z : Ω → Δ}
    {T : Finset (Fin (n + 1))} {ω ω' : Ω}
    (h : (coordinateRestriction E T ω, Z ω) =
      (coordinateRestriction E T ω', Z ω')) :
    Z ω = Z ω' :=
  congrArg Prod.snd h

-- Project 11 · P.M23321 · lines 79–80
/-- Exclude the selected index and its successor, when the successor is in range. -/
def otherCoordinates (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ (i : ℕ) + 1

theorem mem_otherCoordinates (i a : Fin n) :
    a ∈ otherCoordinates i ↔ a ≠ i ∧ (a : ℕ) ≠ (i : ℕ) + 1 := by
  simp [otherCoordinates]

-- Project 11 · P.M23321 · lines 81–84
theorem succ_notMem_otherCoordinates (i : Fin n) :
    i.succ ∉ (otherCoordinates i).image Fin.castSucc := by
  intro h
  obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h
  exact ((mem_otherCoordinates i a).mp ha).2
    (by simpa [Fin.ext_iff] using e)

-- Project 11 · P.M23321 · lines 85–87
theorem castSucc_notMem_insert_otherCoordinates (i : Fin n) :
    i.castSucc ∉ insert i.succ ((otherCoordinates i).image Fin.castSucc) := by
  intro h
  rcases Finset.mem_insert.mp h with e | h'
  · exact (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne e
  · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h'
    exact ((mem_otherCoordinates i a).mp ha).1 (Fin.castSucc_injective n e)

-- Project 11 · P.M23321 · lines 88–93
/-- Recover the inserted coordinate, the original restriction, and the side data. -/
theorem coordinateRestriction_insert_eq
    {E : Ω → Fin (n + 1) → ZMod N} {Z : Ω → Δ}
    {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} {ω ω' : Ω}
    (h : (coordinateRestriction E (insert b T) ω, Z ω) =
      (coordinateRestriction E (insert b T) ω', Z ω')) :
    (E ω b, (coordinateRestriction E T ω, Z ω)) =
      (E ω' b, (coordinateRestriction E T ω', Z ω')) := by
  have hR : coordinateRestriction E (insert b T) ω =
      coordinateRestriction E (insert b T) ω' :=
    congrArg Prod.fst h
  have hZ : Z ω = Z ω' := congrArg Prod.snd h
  have hb : E ω b = E ω' b :=
    congrFun hR ⟨b, Finset.mem_insert_self b T⟩
  have hT : coordinateRestriction E T ω = coordinateRestriction E T ω' := by
    funext t
    exact congrFun hR ⟨t.val, Finset.mem_insert.mpr (Or.inr t.property)⟩
  rw [hb, hT, hZ]

/-!
The source excerpt does not include the definitions of its sample space,
uniformity predicate, or independence predicate. The following finite-sample
version uses a list of equally weighted observations. Repeated entries retain
their multiplicities.

Uniformity means invariance of every natural-valued test sum under translation.
Independence means that replacing the first observation by an independent
sample preserves every joint test sum. Both definitions use unnormalized
sums, so the proofs introduce no division or nonzero-denominator assumptions.
-/

namespace CoordinateSample

variable {A B C D : Type*}

/-- Sum a test function over the sample, retaining repeated observations. -/
def sampleSum (s : List Ω) (f : Ω → ℕ) : ℕ :=
  (s.map f).sum

private theorem sampleSum_add (s : List Ω) (f g : Ω → ℕ) :
    sampleSum s (fun ω => f ω + g ω) = sampleSum s f + sampleSum s g := by
  induction s with
  | nil => simp [sampleSum]
  | cons a s ih =>
    simp only [sampleSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

private theorem sampleSum_zero (s : List Ω) :
    sampleSum s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [sampleSum, List.map_cons, List.sum_cons, zero_add] at ih ⊢
    exact ih

private theorem sampleSum_swap (s : List Ω) (t : List Δ) (f : Ω → Δ → ℕ) :
    sampleSum s (fun ω => sampleSum t (f ω)) =
      sampleSum t (fun δ => sampleSum s (fun ω => f ω δ)) := by
  induction s with
  | nil =>
    change 0 = sampleSum t (fun _ => 0)
    exact (sampleSum_zero t).symm
  | cons a s ih =>
    have h := sampleSum_add t (f a) (fun δ => sampleSum s (fun ω => f ω δ))
    simp only [sampleSum, List.map_cons, List.sum_cons] at ih h ⊢
    rw [ih, h]

/-- Every translation preserves the finite distribution of `E`. -/
def Uniform (s : List Ω) [Add A] (E : Ω → A) : Prop :=
  ∀ (d : A) (f : A → ℕ),
    sampleSum s (fun ω => f (E ω + d)) = sampleSum s (fun ω => f (E ω))

/-- Joint test sums agree with the sums obtained from two separate samples. -/
def Indep (s : List Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ F : A → B → ℕ,
    sampleSum s (fun ω => sampleSum s (fun _ => F (X ω) (Y ω))) =
      sampleSum s (fun ω => sampleSum s (fun η => F (X η) (Y ω)))

variable {s : List Ω} {E : Ω → Fin (n + 1) → ZMod N} {Z : Ω → Δ}

-- Project 11 · P.M23321 · lines 22–35
/-- A surjective additive shear followed by truncation preserves uniformity. -/
theorem uniform_coordinateShearDrop [NeZero N] (hE : Uniform s E)
    (i : Fin n) (v : ℤ) :
    Uniform s (fun ω => coordinateShearDrop i v (E ω)) := by
  intro d f
  obtain ⟨x, hx⟩ := coordinateShearDrop_surjective i v d
  simpa only [map_add, hx] using
    hE x (fun y => f (coordinateShearDrop i v y))

-- Project 11 · P.M23321 · lines 13–20, 49–53
theorem uniform_coordinateRestriction [NeZero N] (hE : Uniform s E)
    (T : Finset (Fin (n + 1))) :
    Uniform s (coordinateRestriction E T) := by
  intro d f
  obtain ⟨x, hx⟩ := coordinateRestriction_surjective T d
  subst d
  exact hE x (fun y => f (fun t : T => y t))

theorem uniform_coordinate [NeZero N] (hE : Uniform s E)
    (b : Fin (n + 1)) :
    Uniform s (fun ω => E ω b) := by
  intro d f
  exact hE (fun _ => d) (fun y => f (y b))

theorem uniform_castSucc [NeZero N] (hE : Uniform s E) :
    Uniform s (fun ω => fun a : Fin n => E ω a.castSucc) := by
  intro d f
  let x : Fin (n + 1) → ZMod N := Fin.snoc d 0
  have hx (a : Fin n) : x a.castSucc = d a := by
    simp [x]
  have hproj (ω : Ω) :
      (fun a : Fin n => (E ω + x) a.castSucc) =
        (fun a : Fin n => E ω a.castSucc) + d := by
    funext a
    simp only [Pi.add_apply, hx]
  refine Eq.trans ?_ (hE x (fun y => f (fun a : Fin n => y a.castSucc)))
  apply congrArg (sampleSum s)
  funext ω
  exact congrArg f (hproj ω).symm

-- Project 11 · P.M23321 · lines 19–20, 90–93
/-- Deterministic projections of independent observations remain independent. -/
theorem Indep.map {X : Ω → A} {Y : Ω → B}
    (h : Indep s X Y) (f : A → C) (g : B → D) :
    Indep s (fun ω => f (X ω)) (fun ω => g (Y ω)) := by
  intro F
  exact h (fun x y => F (f x) (g y))

/-- Translate the tuple while keeping its independent side observation fixed. -/
private theorem joint_translation (hE : Uniform s E) (hEZ : Indep s E Z)
    (d : Fin (n + 1) → ZMod N)
    (F : (Fin (n + 1) → ZMod N) → Δ → ℕ) :
    sampleSum s (fun ω => sampleSum s (fun _ => F (E ω + d) (Z ω))) =
      sampleSum s (fun ω => sampleSum s (fun _ => F (E ω) (Z ω))) := by
  refine (hEZ (fun x z => F (x + d) z)).trans (Eq.trans ?_ (hEZ F).symm)
  apply congrArg (sampleSum s)
  funext ω
  exact hE d (fun x => F x (Z ω))

/-- Cancel the common multiplicity of the second sample. -/
private theorem sampleSum_const (s : List Ω) (a : ℕ) :
    sampleSum s (fun _ => a) = s.length * a := by
  induction s with
  | nil => simp [sampleSum]
  | cons b s ih =>
    simp only [sampleSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, one_mul, Nat.add_comm]

private theorem sampleSum_mul_left (s : List Ω) (a : ℕ) (f : Ω → ℕ) :
    sampleSum s (fun ω => a * f ω) = a * sampleSum s f := by
  induction s with
  | nil => simp [sampleSum]
  | cons b s ih =>
    simp only [sampleSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add]

private theorem joint_translation_single (hE : Uniform s E) (hEZ : Indep s E Z)
    (d : Fin (n + 1) → ZMod N)
    (F : (Fin (n + 1) → ZMod N) → Δ → ℕ) :
    sampleSum s (fun ω => F (E ω + d) (Z ω)) =
      sampleSum s (fun ω => F (E ω) (Z ω)) := by
  have h := joint_translation hE hEZ d F
  simp only [sampleSum_const, sampleSum_mul_left] at h
  cases s with
  | nil => rfl
  | cons a s =>
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h

/-- A supported translation separates selected coordinates from the remaining data. -/
private theorem indep_supported_projection
    (hE : Uniform s E) (hEZ : Indep s E Z)
    (π : (Fin (n + 1) → ZMod N) → A)
    (ρ : (Fin (n + 1) → ZMod N) → Δ → B)
    (τ : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N)
    (hs : ∀ x y, π (x + τ y) = π (y + x))
    (hr : ∀ x y z, ρ (x + τ y) z = ρ x z) :
    Indep s (fun ω => π (E ω)) (fun ω => ρ (E ω) (Z ω)) := by
  intro F
  let G : Ω → Ω → ℕ :=
    fun ω η => F (π (E η + E ω)) (ρ (E ω) (Z ω))
  have h₁ (η : Ω) :
      sampleSum s (fun ω => F (π (E ω)) (ρ (E ω) (Z ω))) =
        sampleSum s (fun ω => G ω η) := by
    refine (joint_translation_single hE hEZ (τ (E η))
      (fun x z => F (π x) (ρ x z))).symm.trans ?_
    apply congrArg (sampleSum s)
    funext ω
    change F (π (E ω + τ (E η))) (ρ (E ω + τ (E η)) (Z ω)) =
      F (π (E η + E ω)) (ρ (E ω) (Z ω))
    rw [hs, hr]
  have h₂ (ω : Ω) :
      sampleSum s (fun η => G ω η) =
        sampleSum s (fun η => F (π (E η)) (ρ (E ω) (Z ω))) := by
    exact hE (E ω) (fun x => F (π x) (ρ (E ω) (Z ω)))
  calc
    _ = sampleSum s (fun _ => sampleSum s
        (fun ω => F (π (E ω)) (ρ (E ω) (Z ω)))) :=
      sampleSum_swap s s (fun ω _ => F (π (E ω)) (ρ (E ω) (Z ω)))
    _ = sampleSum s (fun η => sampleSum s (fun ω => G ω η)) :=
      congrArg (sampleSum s) (funext h₁)
    _ = sampleSum s (fun ω => sampleSum s (fun η => G ω η)) :=
      (sampleSum_swap s s G).symm
    _ = _ := congrArg (sampleSum s) (funext h₂)

-- Project 11 · P.M23321 · lines 16–20
/-- A coordinate outside `T` is independent of the restriction to `T` and `Z`. -/
theorem indep_coordinateRestriction [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z)
    {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep s (fun ω => E ω b) (fun ω => (coordinateRestriction E T ω, Z ω)) := by
  refine indep_supported_projection hE hEZ (fun x => x b)
    (fun x z => ((fun t : T => x t), z))
    (fun y a => if a = b then y b else 0) ?_ ?_
  · intro x y
    simp [add_comm]
  · intro x y z
    refine Prod.ext ?_ rfl
    funext t
    have ht : (t : Fin (n + 1)) ≠ b := fun e => hb (e ▸ t.property)
    simp [ht]

-- Project 11 · P.M23321 · lines 59–60
theorem indep_castSucc_restriction [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z)
    {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) :
    Indep s (fun ω => E ω a.castSucc)
      (fun ω => (coordinateRestriction E (T.image Fin.castSucc) ω, Z ω)) :=
  indep_coordinateRestriction hE hEZ (castSucc_notMem_image ha)

-- Project 11 · P.M23321 · lines 88–93
theorem indep_coordinate_insert [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z)
    {T : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (ha : a ∉ insert b T) :
    Indep s (fun ω => E ω a)
      (fun ω => (E ω b, (coordinateRestriction E T ω, Z ω))) := by
  let g : ((↥(insert b T) → ZMod N) × Δ) → ZMod N × ((T → ZMod N) × Δ) :=
    fun q => (q.1 ⟨b, Finset.mem_insert_self b T⟩,
      ((fun t : T => q.1 ⟨t.val, Finset.mem_insert.mpr (Or.inr t.property)⟩), q.2))
  exact (indep_coordinateRestriction hE hEZ ha).map id g

-- Project 11 · P.M23321 · lines 88–95
/-- Two selected coordinates are jointly independent of the remaining slice. -/
theorem indep_coordinate_pair [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z)
    {T : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (ha : a ∉ insert b T) (hb : b ∉ T) :
    Indep s (fun ω => (E ω a, E ω b))
      (fun ω => (coordinateRestriction E T ω, Z ω)) := by
  have hab : a ≠ b := fun e => ha (Finset.mem_insert.mpr (Or.inl e))
  have haT : a ∉ T := fun h => ha (Finset.mem_insert.mpr (Or.inr h))
  refine indep_supported_projection hE hEZ (fun x => (x a, x b))
    (fun x z => ((fun t : T => x t), z))
    (fun y c => if c = a then y a else if c = b then y b else 0) ?_ ?_
  · intro x y
    simp [hab, hab.symm, add_comm]
  · intro x y z
    refine Prod.ext ?_ rfl
    funext t
    have hta : (t : Fin (n + 1)) ≠ a := fun e => haT (e ▸ t.property)
    have htb : (t : Fin (n + 1)) ≠ b := fun e => hb (e ▸ t.property)
    simp [hta, htb]

-- Project 11 · P.M23321 · lines 81–93
theorem indep_castSucc_succ_otherCoordinates [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z) (i : Fin n) :
    Indep s (fun ω => E ω i.castSucc)
      (fun ω => (E ω i.succ,
        (coordinateRestriction E ((otherCoordinates i).image Fin.castSucc) ω, Z ω))) :=
  indep_coordinate_insert hE hEZ (castSucc_notMem_insert_otherCoordinates i)

-- Project 11 · P.M23321 · lines 81–84, 94–95
theorem indep_succ_otherCoordinates [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z) (i : Fin n) :
    Indep s (fun ω => E ω i.succ)
      (fun ω => (coordinateRestriction E
        ((otherCoordinates i).image Fin.castSucc) ω, Z ω)) :=
  indep_coordinateRestriction hE hEZ (succ_notMem_otherCoordinates i)

-- Project 11 · P.M23321 · lines 94–95
theorem indep_adjacentPair_otherCoordinates [NeZero N]
    (hE : Uniform s E) (hEZ : Indep s E Z) (i : Fin n) :
    Indep s (fun ω => (E ω i.castSucc, E ω i.succ))
      (fun ω => (coordinateRestriction E
        ((otherCoordinates i).image Fin.castSucc) ω, Z ω)) :=
  indep_coordinate_pair hE hEZ (castSucc_notMem_insert_otherCoordinates i)
    (succ_notMem_otherCoordinates i)

end CoordinateSample

end

end RationalAbcReading.Lifts

/-!
## Verification record

Packet `P.M23321` remains open.

The source references above identify the corresponding Project 11 lines.
The full shear equivalence and its inverse make the construction in lines
24–34 explicit. The finite-sample independence results use concrete test
sums. The supplied excerpt does not establish that these definitions agree
with the original probability API.

Target build command

`lake env lean RationalAbc/Lifts/CoordinateShear.lean`

Build result

running the build command.
-/
