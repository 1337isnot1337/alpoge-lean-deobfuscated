import RationalAbc.Lifts.MetricCone
import Mathlib.Data.Nat.Prime.Basic
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tower equivariance and adjacent-level distance bounds

Reading edition of MIT Project 11, `P.M97183`, lines 15–213, and
`P.M14952`, lines 11–206.

The auxiliary structures below specify the interfaces of the probability,
filtration, and projection constructions imported by the original files.
They keep those dependencies explicit. The tower calculations use concrete
prime-power residue rings, integer representatives, and metric distances.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.TowerEquivariance

variable {Ω G F : Type}

/-- The joint observation of two random variables. -/
def pair {α β : Type} (A : Ω → α) (B : Ω → β) : Ω → α × β :=
  fun ω => (A ω, B ω)

/-- An observation is determined by another observation if it is constant
on each of its fibers. -/
def Determined {α β : Type} (A : Ω → α) (B : Ω → β) : Prop :=
  ∀ ω ω', B ω = B ω' → A ω = A ω'

theorem determined_refl {α : Type} (A : Ω → α) :
    Determined A A :=
  fun _ _ h => h

theorem determined_left {α β : Type} (A : Ω → α) (B : Ω → β) :
    Determined A (pair A B) :=
  fun _ _ h => congrArg Prod.fst h

theorem determined_right {α β : Type} (A : Ω → α) (B : Ω → β) :
    Determined B (pair A B) :=
  fun _ _ h => congrArg Prod.snd h

theorem Determined.trans {α β γ : Type} {A : Ω → α} {B : Ω → β}
    {D : Ω → γ} (h₁ : Determined A B) (h₂ : Determined B D) :
    Determined A D :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem Determined.pair {α β γ : Type} {A : Ω → α} {B : Ω → β}
    {D : Ω → γ} (h₁ : Determined A D) (h₂ : Determined B D) :
    Determined (TowerEquivariance.pair A B) D :=
  fun ω ω' e => Prod.ext (h₁ ω ω' e) (h₂ ω ω' e)

theorem determined_comp {α β : Type} (f : α → β) (A : Ω → α) :
    Determined (f ∘ A) A :=
  fun _ _ e => congrArg f e

/-- An integer-parametrized line in a residue ring. -/
def line {k : ℕ} (A B : Ω → ZMod k) (s : ℤ) : Ω → ZMod k :=
  fun ω => A ω + (s : ZMod k) * B ω

theorem line_determined {k : ℕ} (A B : Ω → ZMod k) (s : ℤ) :
    Determined (line A B s) (pair A B) := by
  intro ω ω' e
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  change A ω = A ω' at e₁
  change B ω = B ω' at e₂
  simp only [line, e₁, e₂]

theorem line_translate {k : ℕ} (A B : Ω → ZMod k) (s : ℤ) :
    line (line A B 6) B (s - 6) = line A B s := by
  funext ω
  simp only [line]
  push_cast
  ring

theorem line_add {k : ℕ} (A B E D : Ω → ZMod k) (s : ℤ) :
    line (A + E) (B + D) s = line A B s + line E D s := by
  funext ω
  simp only [line, Pi.add_apply]
  ring

theorem add_determined {k : ℕ} (A B : Ω → ZMod k) :
    Determined (A + B) (pair A B) := by
  intro ω ω' e
  exact congrArg (fun z : ZMod k × ZMod k => z.1 + z.2) e

theorem shear_left_determined {k : ℕ} (A B : Ω → ZMod k) :
    Determined (pair (A + B) B) (pair A B) :=
  (add_determined A B).pair (determined_right A B)

theorem shear_left_inverse_determined {k : ℕ} (A B : Ω → ZMod k) :
    Determined (pair A B) (pair (A + B) B) := by
  intro ω ω' e
  have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
  have e₂ : B ω = B ω' := congrArg Prod.snd e
  rw [e₂] at e₁
  exact Prod.ext (add_right_cancel e₁) e₂

theorem shear_right_determined {k : ℕ} (A B : Ω → ZMod k) :
    Determined (pair A (B + A)) (pair A B) := by
  intro ω ω' e
  have e₁ : A ω = A ω' := congrArg Prod.fst e
  have e₂ : B ω = B ω' := congrArg Prod.snd e
  exact Prod.ext e₁ (congrArg₂ (· + ·) e₂ e₁)

theorem shear_right_inverse_determined {k : ℕ} (A B : Ω → ZMod k) :
    Determined (pair A B) (pair A (B + A)) := by
  intro ω ω' e
  have e₁ : A ω = A ω' := congrArg Prod.fst e
  have e₂ : B ω + A ω = B ω' + A ω' := congrArg Prod.snd e
  rw [e₁] at e₂
  exact Prod.ext e₁ (add_right_cancel e₂)

/-- The canonical reduction, with divisibility given directly by the
factorization of the successor power. -/
def levelReduction (p j : ℕ) :
    ZMod (p ^ (j + 1)) →+* ZMod (p ^ j) :=
  ZMod.castHom (show p ^ j ∣ p ^ (j + 1) by
    rw [pow_succ]
    exact dvd_mul_right _ _) _

/-- A filtration-valued map at level `j`. -/
abbrev LevelMap (Ω F : Type) (p j : ℕ) :=
  (Ω → ZMod (p ^ j)) → F

/-- Pull a filtration-valued map back to the next level. -/
def up {p j : ℕ} (z : LevelMap Ω F p j) : LevelMap Ω F p (j + 1) :=
  fun A => z (levelReduction p j ∘ A)

theorem up_add {p j : ℕ} (z : LevelMap Ω F p j)
    (A B : Ω → ZMod (p ^ (j + 1))) :
    up z (A + B) =
      z ((levelReduction p j ∘ A) + (levelReduction p j ∘ B)) := by
  unfold up
  apply congrArg z
  funext ω
  simp only [Function.comp_apply, Pi.add_apply, map_add]

/-- Probability and symmetry operations used by the two tower arguments. -/
structure ObservationSpace (Ω G : Type) where
  act : G → Ω → Ω
  localObs : {α : Type} → (Ω → α) → Prop
  uniform : {α : Type} → (Ω → α) → Prop
  independent : {α β : Type} → (Ω → α) → (Ω → β) → Prop
  probability : (Ω → Prop) → ℝ
  uniform_local : ∀ {α : Type} {A : Ω → α}, uniform A → localObs A
  local_pair : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    localObs A → localObs B → localObs (pair A B)
  local_mono : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    localObs B → Determined A B → localObs A
  uniform_pair : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    uniform (pair A B) ↔ uniform A ∧ uniform B ∧ independent A B
  independent_symm : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    independent A B → independent B A
  independent_mono : ∀ {α β γ δ : Type}
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {D : Ω → δ},
    independent A B → Determined C A → Determined D B → independent C D
  independent_exchange : ∀ {α β γ : Type}
    {A : Ω → α} {B : Ω → β} {D : Ω → γ},
    independent A (pair B D) → independent B D →
      independent (pair A B) D ∧ independent B (pair A D)
  uniform_line : ∀ {k : ℕ} [NeZero k] {A B : Ω → ZMod k},
    uniform (pair A B) → ∀ s : ℤ, uniform (pair (line A B s) B)
  uniform_shift : ∀ {k : ℕ} [NeZero k] {α : Type}
    {A : Ω → ZMod k} {B : Ω → α} {D : Ω → ZMod k},
    uniform A → independent A B → Determined D B →
      uniform (A + D) ∧ independent (A + D) B
  uniform_reduce : ∀ {p j : ℕ} [Fact p.Prime] [NeZero p]
    {A : Ω → ZMod (p ^ (j + 1))},
    uniform A → uniform (levelReduction p j ∘ A)
  uniform_act : ∀ {α : Type} {A : Ω → α},
    uniform A → ∀ g : G, uniform (A ∘ act g)
  fresh : ∀ (α : Type) [Fintype α] [Nonempty α]
    {β : Type} {B : Ω → β}, localObs B →
      ∃ A : Ω → α, uniform A ∧ independent A B
  constant_local : localObs (fun _ : Ω => ())
  shear : ∀ {k : ℕ} [NeZero k] {A B E D : Ω → ZMod k},
    uniform (pair A B) → independent (pair A B) (pair E D) →
      ∃ g : G, A ∘ act g = A + E ∧ B ∘ act g = B + D ∧
        pair E D ∘ act g = pair E D
  transport : ∀ {α : Type} {A B : Ω → α},
    uniform A → uniform B → ∃ g : G, A ∘ act g = B
  probability_mono : ∀ {P Q : Ω → Prop},
    (∀ ω, P ω → Q ω) → probability P ≤ probability Q

namespace ObservationSpace

variable (S : ObservationSpace Ω G)

theorem fixed_of_determined {α β : Type} {A : Ω → α} {B : Ω → β}
    (g : G) (hB : B ∘ S.act g = B) (h : Determined A B) :
    A ∘ S.act g = A := by
  funext ω
  exact h _ _ (congrFun hB ω)

theorem act_pair {α β : Type} (g : G) (A : Ω → α) (B : Ω → β) :
    pair A B ∘ S.act g = pair (A ∘ S.act g) (B ∘ S.act g) :=
  rfl

theorem act_line {k : ℕ} (g : G) (A B : Ω → ZMod k) (s : ℤ) :
    line A B s ∘ S.act g = line (A ∘ S.act g) (B ∘ S.act g) s :=
  rfl

theorem uniform_add {k : ℕ} [NeZero k] {A B : Ω → ZMod k}
    (h : S.uniform (pair A B)) :
    S.uniform (A + B) ∧ S.independent (A + B) B := by
  obtain ⟨hA, _, hi⟩ := S.uniform_pair.mp h
  exact S.uniform_shift hA hi (determined_refl B)

theorem uniform_line_first {k : ℕ} [NeZero k] {A B : Ω → ZMod k}
    (h : S.uniform (pair A B)) (s : ℤ) :
    S.uniform (line A B s) :=
  (S.uniform_pair.mp (S.uniform_line h s)).1

theorem uniform_pair_reduce {p j : ℕ} [Fact p.Prime] [NeZero p]
    {A B : Ω → ZMod (p ^ (j + 1))} (h : S.uniform (pair A B)) :
    S.uniform (pair (levelReduction p j ∘ A) (levelReduction p j ∘ B)) := by
  obtain ⟨hA, hB, hi⟩ := S.uniform_pair.mp h
  exact S.uniform_pair.mpr
    ⟨S.uniform_reduce (p := p) (j := j) hA,
      S.uniform_reduce (p := p) (j := j) hB,
      S.independent_mono hi
        (determined_comp (levelReduction p j) A)
        (determined_comp (levelReduction p j) B)⟩

theorem independent_lines {k : ℕ} {A B E D : Ω → ZMod k}
    (hi : S.independent (pair A B) (pair E D)) (s : ℤ) :
    S.independent (line A B s) (line E D s) :=
  S.independent_mono hi (line_determined A B s) (line_determined E D s)

theorem uniform_lines {k : ℕ} [NeZero k] {A B E D : Ω → ZMod k}
    (hA : S.uniform (pair A B)) (hE : S.uniform (pair E D))
    (hi : S.independent (pair A B) (pair E D)) (s : ℤ) :
    S.uniform (pair (line A B s) (line E D s)) :=
  S.uniform_pair.mpr
    ⟨S.uniform_line_first hA s, S.uniform_line_first hE s,
      S.independent_lines hi s⟩

end ObservationSpace

variable [MetricSpace F] [SMul ℝ≥0 F] [SMul G F]

/-- The geometric operations used in the original filtration arguments. -/
structure Geometry (Ω G F : Type) [MetricSpace F] [SMul ℝ≥0 F]
    [SMul G F] (S : ObservationSpace Ω G) where
  join : F → F → F
  size : F → ℝ
  defect : F → ℝ
  regular : F → Prop
  fixed : {α : Type} → (Ω → α) → F → Prop
  project : {α : Type} → (Ω → α) → F → F
  noise : {α : Type} → (Ω → α) → F
  combine : ℝ≥0 → (Fin 3 → F) → F
  offsets : Fin 3 → ℤ
  join_comm : ∀ a b : F, join a b = join b a
  join_dist : ∀ a b c d : F, dist (join a b) (join c d) ≤ dist a c + dist b d
  join_size : ∀ a b : F, size (join a b) ≤ size a + size b
  scale_size : ∀ (l : ℝ≥0) (a : F), size (l • a) = (l : ℝ) * size a
  scale_dist : ∀ (l : ℝ≥0) (a b : F),
    dist (l • a) (l • b) = (l : ℝ) * dist a b
  act_dist : ∀ (g : G) (a b : F), dist (g • a) (g • b) = dist a b
  act_join : ∀ (g : G) (a b : F), g • join a b = join (g • a) (g • b)
  act_scale : ∀ (g : G) (l : ℝ≥0) (a : F), g • (l • a) = l • (g • a)
  fixed_mono : ∀ {α β : Type} {A : Ω → α} {B : Ω → β} {a : F},
    fixed A a → Determined A B → fixed B a
  fixed_join : ∀ {α : Type} {A : Ω → α} {a b : F},
    fixed A a → fixed A b → fixed A (join a b)
  fixed_scale : ∀ {α : Type} {A : Ω → α} {a : F},
    fixed A a → ∀ l : ℝ≥0, fixed A (l • a)
  fixed_act : ∀ {α : Type} {A : Ω → α} {a : F},
    fixed A a → ∀ g : G, A ∘ S.act g = A → g • a = a
  fixed_of_equivariant : ∀ {α : Type} {A : Ω → α} {a : F},
    S.localObs A → (∀ g : G, A ∘ S.act g = A → g • a = a) → fixed A a
  regular_scale : ∀ {a : F}, regular a → ∀ l : ℝ≥0, regular (l • a)
  regular_join : ∀ {α β : Type} {A : Ω → α} {B : Ω → β} {a b : F},
    S.independent A B → regular a → fixed A a → fixed B b →
      regular b → regular (join a b)
  interchange : ∀ {α β γ : Type} {A : Ω → α} {B : Ω → β} {K : Ω → γ}
    {a b c d : F},
    S.independent A B → S.independent (pair A B) K →
    regular a → fixed A a → regular b → fixed B b → fixed K c → fixed K d →
      join (join a b) (join c d) = join (join b d) (join a c)
  scale_join : ∀ (l : ℝ≥0) (a b : F), l • join a b = join (l • a) (l • b)
  noise_fixed : ∀ {α : Type} {A : Ω → α}, S.localObs A → fixed A (noise A)
  noise_regular : ∀ {α : Type} {A : Ω → α}, S.localObs A → regular (noise A)
  noise_act : ∀ {α : Type} {A : Ω → α}, S.localObs A →
    ∀ g : G, g • noise A = noise (A ∘ S.act g)
  noise_pair : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    S.independent A B → noise (pair A B) = join (noise A) (noise B)
  noise_congr : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    Determined A B → Determined B A → noise A = noise B
  noise_size : ∀ {α : Type} [Fintype α] {A : Ω → α},
    S.uniform A → size (noise A) ≤ √(Real.log (Fintype.card α))
  noise_continuity : ∀ {α : Type} [Fintype α] {A B : Ω → α} {ε : ℝ},
    S.uniform A → S.uniform B →
    S.probability (fun ω => A ω ≠ B ω) ≤ ε →
    0 ≤ ε → ε ≤ 1 / 16 →
    dist (noise A) (noise B) ≤
      4 * √(Real.binEntropy ε + ε * Real.log (Fintype.card α))
  project_congr : ∀ {α β : Type} {A : Ω → α} {B : Ω → β},
    Determined A B → Determined B A → ∀ a : F, project A a = project B a
  project_dist : ∀ {α : Type} (A : Ω → α) (a b : F),
    dist (project A a) (project A b) ≤ dist a b
  project_act : ∀ {α : Type} (A : Ω → α) (a : F) (g : G),
    g • project A a = project (A ∘ S.act g) (g • a)
  project_fixed : ∀ {α : Type} (A : Ω → α) (a : F),
    fixed A (project A a)
  project_join : ∀ {α β γ δ : Type}
    {A : Ω → α} {B : Ω → β} {K : Ω → γ} {E : Ω → δ}
    {a b c : F},
    S.independent A B → S.independent (pair A B) K →
    Determined E K → regular a → fixed A a → regular b → fixed B b →
    fixed K c →
    project (pair A E) (join (join a b) c) = join a (project E c)
  project_error : ∀ {α β γ δ : Type}
    {A : Ω → α} {B : Ω → β} {K : Ω → γ} {E : Ω → δ}
    {a b : F} {D ν : ℝ},
    S.independent A B → Determined K A → Determined E B →
    fixed A a → fixed B b → regular a → regular (project K a) →
    size a ≤ D → defect (project E b) ≤ ν →
    dist (project (pair K E) (join a b)) (join (project K a) (project E b)) ≤
      √(2 * D * ν)
  combine_fixed : ∀ {p : ℕ} [Fact p.Prime] [NeZero p]
    {α : Type} {A : Ω → α} {f : Fin 3 → F},
    7 ≤ p → S.localObs A → (∀ i : Fin 3, fixed A (f i)) →
    ∀ θ : ℝ≥0, fixed A (combine θ f)
  combine_move : ∀ {p : ℕ} [Fact p.Prime] [NeZero p]
    {α : Type} {A : Ω → α} {f : Fin 3 → F},
    7 ≤ p → S.localObs A → (∀ i : Fin 3, fixed A (f i)) →
    ∀ (θ : ℝ≥0) (g : G),
    dist (g • combine θ f) (combine θ f) ≤
      ∑ i : Fin 3, dist (g • f i) (f i)

variable {S : ObservationSpace Ω G} (C : Geometry Ω G F S)

/-- Equivariance on uniform observations. -/
def Equivariant {α : Type} (z : (Ω → α) → F) : Prop :=
  ∀ (g : G) (A : Ω → α), S.uniform A → g • z A = z (A ∘ S.act g)

/-- Equivariance and regularity on uniform observations. -/
def RegularMap {α : Type} (z : (Ω → α) → F) : Prop :=
  Equivariant (S := S) z ∧
    ∀ A : Ω → α, S.uniform A → C.regular (z A)

theorem equivariant_fixed {α : Type} {z : (Ω → α) → F}
    (hz : Equivariant (S := S) z) {A : Ω → α} (hA : S.uniform A) :
    C.fixed A (z A) := by
  refine C.fixed_of_equivariant (S.uniform_local hA) ?_
  intro g hg
  rw [hz g A hA, hg]

theorem equivariant_fixed_action {α : Type} {z : (Ω → α) → F}
    (hz : Equivariant (S := S) z) {A : Ω → α} (hA : S.uniform A)
    (g : G) (hg : A ∘ S.act g = A) :
    g • z A = z A := by
  rw [hz g A hA, hg]

variable {p j : ℕ} [Fact p.Prime] [NeZero p]

-- Project 11 · P.M97183 · lines 26–26
/-- Equivariance survives pullback to the successor level. -/
theorem equivariant_up {z : LevelMap Ω F p j}
    (hz : Equivariant (S := S) z) :
    Equivariant (S := S) (up z) := by
  intro g A hA
  exact hz g (levelReduction p j ∘ A)
    (S.uniform_reduce (p := p) (j := j) hA)

theorem regular_up {z : LevelMap Ω F p j} (hz : RegularMap C z) :
    RegularMap C (up z) := by
  refine ⟨equivariant_up (p := p) (j := j) hz.1, ?_⟩
  intro A hA
  exact hz.2 (levelReduction p j ∘ A)
    (S.uniform_reduce (p := p) (j := j) hA)

/-- Combine the three prescribed observations relative to a base point. -/
def towerCombine (θ : ℝ≥0) (y : LevelMap Ω F p (j + 1))
    (y' : LevelMap Ω F p j) (E D : Ω → ZMod (p ^ (j + 1))) : F :=
  C.combine θ fun i =>
    C.join (y (line E D (C.offsets i - 6))) (up y' D)

-- Project 11 · P.M97183 · lines 15–24
/-- Centering the three observations at parameter six restores the original
line parameters. -/
theorem towerCombine_at_six (θ : ℝ≥0) (y : LevelMap Ω F p (j + 1))
    (y' : LevelMap Ω F p j) (E D : Ω → ZMod (p ^ (j + 1))) :
    towerCombine C θ y y' (line E D 6) D =
      C.combine θ fun i => C.join (y (line E D (C.offsets i))) (up y' D) := by
  unfold towerCombine
  apply congrArg (C.combine θ)
  funext i
  rw [line_translate]

-- Project 11 · P.M97183 · lines 28–31
/-- The two adjacent-level values are fixed by their joint observation. -/
theorem tower_pair_fixed {y : LevelMap Ω F p (j + 1)}
    {y' : LevelMap Ω F p j}
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    {E D : Ω → ZMod (p ^ (j + 1))} (hE : S.uniform (pair E D))
    (s : ℤ) :
    C.fixed (pair E D) (C.join (y (line E D s)) (up y' D)) := by
  refine C.fixed_join ?_ ?_
  · exact C.fixed_mono
      (equivariant_fixed C hy (S.uniform_line_first hE s))
      (line_determined E D s)
  · exact C.fixed_mono
      (equivariant_fixed C (equivariant_up (p := p) (j := j) hy')
        (S.uniform_pair.mp hE).2.1)
      (determined_right E D)

/-- The split estimate for one tower step. -/
structure TowerStep (l θ R : ℝ≥0) (t : ℝ)
    (x : LevelMap Ω F p (j + 1)) (x' : LevelMap Ω F p j)
    (q : LevelMap Ω F p (j + 1)) : Prop where
  upper : RegularMap C x
  lower : RegularMap C x'
  output : RegularMap C q
  split : ∀ (A B : Ω → ZMod (p ^ (j + 1))) {α : Type}
    (K : Ω → α) (f : Fin 3 → F),
    S.uniform (pair A B) → S.independent (pair A B) K →
    (∀ i : Fin 3, C.fixed K (f i)) →
    dist
      (C.combine θ fun i =>
        C.join (C.join (l • x (line A B (C.offsets i))) (l • up x' B)) (f i))
      (C.join (C.join (q (line A B 6)) (R • up x' B)) (C.combine θ f)) ^ 2 ≤
      20 * (l : ℝ) * t * C.defect (C.combine θ f)

/-- The projected output of a three-point tower combination. -/
def TowerOutput (θ : ℝ≥0) (y : LevelMap Ω F p (j + 1))
    (y' : LevelMap Ω F p j) (z : LevelMap Ω F p (j + 1)) : Prop :=
  Equivariant (S := S) z ∧
    ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      z E = C.project E (towerCombine C θ y y' E D)

variable {l θ R : ℝ≥0} {t π δ d : ℝ}
  {x y q z : LevelMap Ω F p (j + 1)} {x' y' : LevelMap Ω F p j}

-- Project 11 · P.M97183 · lines 35–45
/-- Interchange the two independent pairs in the tower split. -/
theorem tower_interchange (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    {A B E D : Ω → ZMod (p ^ (j + 1))}
    (hA : S.uniform (pair A B)) (hE : S.uniform (pair E D))
    (hi : S.independent (pair A B) (pair E D)) (s : ℤ) :
    C.join (C.join (l • x (line A B s)) (l • up x' B))
      (C.join (y (line E D s)) (up y' D)) =
    C.join (C.join (l • up x' B) (up y' D))
      (C.join (l • x (line A B s)) (y (line E D s))) := by
  obtain ⟨hL, hB, hLB⟩ := S.uniform_pair.mp (S.uniform_line hA s)
  have hx' := regular_up C (p := p) (j := j) hd.lower
  refine C.interchange hLB
    (S.independent_mono hi
      ((line_determined A B s).pair (determined_right A B))
      (determined_refl (pair E D)))
    (C.regular_scale (hd.upper.2 _ hL) l)
    (C.fixed_scale (equivariant_fixed C hd.upper.1 hL) l)
    (C.regular_scale (hx'.2 _ hB) l)
    (C.fixed_scale (equivariant_fixed C hx'.1 hB) l) ?_ ?_
  · exact C.fixed_mono
      (equivariant_fixed C hy (S.uniform_line_first hE s))
      (line_determined E D s)
  · exact C.fixed_mono
      (equivariant_fixed C (equivariant_up (p := p) (j := j) hy')
        (S.uniform_pair.mp hE).2.1)
      (determined_right E D)

include C in
theorem displacement_transfer (g : G) (a b : F) {ε η : ℝ}
    (hclose : dist a b ≤ ε) (hmove : dist (g • a) a ≤ η) :
    dist (g • b) b ≤ η + 2 * ε := by
  have h := dist_triangle4 (g • b) (g • a) a b
  rw [C.act_dist, dist_comm b a] at h
  nlinarith

-- Project 11 · P.M97183 · lines 47–83
/-- The unprojected tower displacement costs three input displacements
and twice the split error. -/
theorem tower_displacement (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (ht : 0 ≤ t)
    (hπ : ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      C.defect (towerCombine C θ y y' E D) ≤ π)
    {A B E D : Ω → ZMod (p ^ (j + 1))}
    (hA : S.uniform (pair A B)) (hE : S.uniform (pair E D))
    (hi : S.independent (pair A B) (pair E D)) (g : G)
    (hg : ∀ i : Fin 3,
      dist (g • C.join (C.join (l • up x' B) (up y' D))
        (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i)))))
        (C.join (C.join (l • up x' B) (up y' D))
          (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i))))) ≤ δ) :
    dist
      (g • C.join (C.join (q (line A B 6)) (R • up x' B))
        (towerCombine C θ y y' (line E D 6) D))
      (C.join (C.join (q (line A B 6)) (R • up x' B))
        (towerCombine C θ y y' (line E D 6) D)) ≤
      3 * δ + 2 * √(20 * (l : ℝ) * t * π) := by
  let f : Fin 3 → F := fun i =>
    C.join (y (line E D (C.offsets i))) (up y' D)
  let b : Fin 3 → F := fun i =>
    C.join (C.join (l • x (line A B (C.offsets i))) (l • up x' B)) (f i)
  have hf : ∀ i : Fin 3, C.fixed (pair E D) (f i) :=
    fun i => tower_pair_fixed C hy hy' hE (C.offsets i)
  have hsplit := hd.split A B (pair E D) f hA hi hf
  have hπ' := hπ (line E D 6) D (S.uniform_line hE 6)
  rw [towerCombine_at_six] at hπ' ⊢
  have hclose :
      dist (C.combine θ b)
        (C.join (C.join (q (line A B 6)) (R • up x' B)) (C.combine θ f)) ≤
        √(20 * (l : ℝ) * t * π) := by
    refine Real.le_sqrt_of_sq_le (hsplit.trans ?_)
    have hcoeff : 0 ≤ 20 * (l : ℝ) * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' hcoeff
  have hlocal := S.local_pair (S.uniform_local hA) (S.uniform_local hE)
  have hb : ∀ i : Fin 3, C.fixed (pair (pair A B) (pair E D)) (b i) := by
    intro i
    have hL := S.uniform_line_first hA (C.offsets i)
    have hB := (S.uniform_pair.mp hA).2.1
    refine C.fixed_join (C.fixed_join ?_ ?_) ?_
    · exact C.fixed_mono
        (C.fixed_scale (equivariant_fixed C hd.upper.1 hL) l)
        ((line_determined A B (C.offsets i)).trans
          (determined_left (pair A B) (pair E D)))
    · exact C.fixed_mono
        (C.fixed_scale
          (equivariant_fixed C
            (equivariant_up (p := p) (j := j) hd.lower.1) hB) l)
        ((determined_right A B).trans
          (determined_left (pair A B) (pair E D)))
    · exact C.fixed_mono (hf i) (determined_right (pair A B) (pair E D))
  have hmove : dist (g • C.combine θ b) (C.combine θ b) ≤ 3 * δ := by
    refine (C.combine_move (p := p) (f := b) hp hlocal hb θ g).trans ?_
    calc
      (∑ i : Fin 3, dist (g • b i) (b i)) ≤ ∑ _i : Fin 3, δ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [b, f]
        rw [tower_interchange C hd hy hy' hA hE hi (C.offsets i)]
        exact hg i
      _ = 3 * δ := by simp
  exact displacement_transfer C g _ _ hclose hmove

-- Project 11 · P.M97183 · lines 85–96
/-- Projection removes the lower-level term from the output. -/
theorem tower_projection (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (hz : TowerOutput C θ y y' z)
    {A B E D : Ω → ZMod (p ^ (j + 1))}
    (hA : S.uniform (pair A B)) (hE : S.uniform (pair E D))
    (hi : S.independent (pair A B) (pair E D)) :
    C.project (pair (line A B 6) (line E D 6))
      (C.join (C.join (q (line A B 6)) (R • up x' B))
        (towerCombine C θ y y' (line E D 6) D)) =
      C.join (q (line A B 6)) (z (line E D 6)) := by
  obtain ⟨hL, hB, hLB⟩ := S.uniform_pair.mp (S.uniform_line hA 6)
  have hx' := regular_up C (p := p) (j := j) hd.lower
  rw [hz.2 (line E D 6) D (S.uniform_line hE 6)]
  refine C.project_join hLB
    (S.independent_mono hi
      ((line_determined A B 6).pair (determined_right A B))
      (determined_refl (pair E D)))
    (line_determined E D 6)
    (hd.output.2 _ hL) (equivariant_fixed C hd.output.1 hL)
    (C.regular_scale (hx'.2 _ hB) R)
    (C.fixed_scale (equivariant_fixed C hx'.1 hB) R) ?_
  rw [towerCombine_at_six]
  exact C.combine_fixed (p := p)
    (f := fun i => C.join (y (line E D (C.offsets i))) (up y' D))
    hp (S.uniform_local hE)
    (fun i => tower_pair_fixed C hy hy' hE (C.offsets i)) θ

theorem project_displacement {α : Type} {A : Ω → α} (g : G)
    (h₁ : Determined (A ∘ S.act g) A)
    (h₂ : Determined A (A ∘ S.act g)) (a : F) :
    dist (g • C.project A a) (C.project A a) ≤ dist (g • a) a := by
  rw [C.project_act, C.project_congr h₁ h₂]
  exact C.project_dist _ _ _

-- Project 11 · P.M97183 · lines 98–110
/-- The same displacement estimate holds after projection whenever the
symmetry preserves the observation partition. -/
theorem projected_tower_displacement (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (hz : TowerOutput C θ y y' z) (ht : 0 ≤ t)
    (hπ : ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      C.defect (towerCombine C θ y y' E D) ≤ π)
    {A B E D : Ω → ZMod (p ^ (j + 1))}
    (hA : S.uniform (pair A B)) (hE : S.uniform (pair E D))
    (hi : S.independent (pair A B) (pair E D)) (g : G)
    (hkeep : Determined (pair (line A B 6) (line E D 6) ∘ S.act g)
      (pair (line A B 6) (line E D 6)))
    (hback : Determined (pair (line A B 6) (line E D 6))
      (pair (line A B 6) (line E D 6) ∘ S.act g))
    (hg : ∀ i : Fin 3,
      dist (g • C.join (C.join (l • up x' B) (up y' D))
        (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i)))))
        (C.join (C.join (l • up x' B) (up y' D))
          (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i))))) ≤ δ) :
    dist (g • C.join (q (line A B 6)) (z (line E D 6)))
      (C.join (q (line A B 6)) (z (line E D 6))) ≤
      3 * δ + 2 * √(20 * (l : ℝ) * t * π) := by
  rw [← tower_projection C hp hd hy hy' hz hA hE hi]
  exact (project_displacement C g hkeep hback _).trans
    (tower_displacement C hp hd hy hy' ht hπ hA hE hi g hg)

/-- The distance bound associated with addition of an independent
uniform observation. -/
def AdditionBound {k : ℕ} (a b : (Ω → ZMod k) → F) (d : ℝ) : Prop :=
  ∀ A B : Ω → ZMod k, S.uniform (pair A B) →
    dist (C.join (a (A + B)) (b B)) (C.join (a A) (b B)) ≤ d

theorem additionBound_of_sample {k : ℕ} [NeZero k]
    {a b : (Ω → ZMod k) → F}
    (ha : Equivariant (S := S) a) (hb : Equivariant (S := S) b)
    {A B : Ω → ZMod k} (hAB : S.uniform (pair A B))
    (h : dist (C.join (a (A + B)) (b B)) (C.join (a A) (b B)) ≤ d) :
    AdditionBound C a b d := by
  intro E D hED
  obtain ⟨g, hg⟩ := S.transport hAB hED
  have hA : A ∘ S.act g = E := by
    funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  have hB : B ∘ S.act g = D := by
    funext ω
    exact congrArg Prod.snd (congrFun hg ω)
  have hsum : (A + B) ∘ S.act g = E + D := by
    change A ∘ S.act g + B ∘ S.act g = _
    rw [hA, hB]
  have h' := (C.act_dist g (C.join (a (A + B)) (b B))
    (C.join (a A) (b B))).trans_le h
  rw [C.act_join, C.act_join, ha g _ (S.uniform_add hAB).1,
    ha g _ (S.uniform_pair.mp hAB).1, hb g _ (S.uniform_pair.mp hAB).2.1,
    hsum, hA, hB] at h'
  exact h'

include C in
theorem scaled_equivariant {α : Type} {a : (Ω → α) → F}
    (ha : Equivariant (S := S) a) (l : ℝ≥0) :
    Equivariant (S := S) (fun A => l • a A) := by
  intro g A hA
  rw [C.act_scale, ha g A hA]

-- Project 11 · P.M97183 · lines 115–176
/-- Propagate the addition bound in the first coordinate. -/
theorem tower_first_addition (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (hz : TowerOutput C θ y y' z) (ht : 0 ≤ t)
    (hπ : ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      C.defect (towerCombine C θ y y' E D) ≤ π)
    (h₁ : AdditionBound C (fun A => l • x A) y d)
    (h₂ : AdditionBound C (fun A => l • x' A) y' d) :
    AdditionBound C q z (6 * d + 2 * √(20 * (l : ℝ) * t * π)) := by
  let K := ZMod (p ^ (j + 1))
  obtain ⟨U, hU, _⟩ := S.fresh (K × K) S.constant_local
  let E : Ω → K := fun ω => (U ω).1
  let D : Ω → K := fun ω => (U ω).2
  have hE : S.uniform (pair E D) := hU
  obtain ⟨V, hV, hiV⟩ := S.fresh (K × K) (S.uniform_local hE)
  let A : Ω → K := fun ω => (V ω).1
  let B : Ω → K := fun ω => (V ω).2
  have hA : S.uniform (pair A B) := hV
  have hi : S.independent (pair A B) (pair E D) := hiV
  obtain ⟨g, hgA, hgB, hgED⟩ := S.shear hA hi
  have hgL : ∀ s : ℤ, line A B s ∘ S.act g = line A B s + line E D s := by
    intro s
    rw [S.act_line, hgA, hgB, line_add]
  have hgE : ∀ s : ℤ, line E D s ∘ S.act g = line E D s :=
    fun s => S.fixed_of_determined g hgED (line_determined E D s)
  have hgD := S.fixed_of_determined g hgED (determined_right E D)
  have hpart : pair (line A B 6) (line E D 6) ∘ S.act g =
      pair (line A B 6 + line E D 6) (line E D 6) := by
    rw [S.act_pair, hgL, hgE]
  have hkeep : Determined (pair (line A B 6) (line E D 6) ∘ S.act g)
      (pair (line A B 6) (line E D 6)) := by
    rw [hpart]
    exact shear_left_determined _ _
  have hback : Determined (pair (line A B 6) (line E D 6))
      (pair (line A B 6) (line E D 6) ∘ S.act g) := by
    rw [hpart]
    exact shear_left_inverse_determined _ _
  have hB := (S.uniform_pair.mp hA).2.1
  have hD := (S.uniform_pair.mp hE).2.1
  have hBD := S.uniform_pair_reduce (p := p) (j := j) (A := B) (B := D)
    (S.uniform_pair.mpr
      ⟨hB, hD, S.independent_mono hi (determined_right A B) (determined_right E D)⟩)
  have hmove : ∀ i : Fin 3,
      dist (g • C.join (C.join (l • up x' B) (up y' D))
        (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i)))))
        (C.join (C.join (l • up x' B) (up y' D))
          (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i))))) ≤
        2 * d := by
    intro i
    rw [C.act_join, C.act_join, C.act_join, C.act_scale, C.act_scale,
      equivariant_up (p := p) (j := j) hd.lower.1 g B hB,
      hd.upper.1 g _ (S.uniform_line_first hA (C.offsets i)), hgL, hgB,
      equivariant_fixed_action (equivariant_up (p := p) (j := j) hy') hD g hgD,
      equivariant_fixed_action hy (S.uniform_line_first hE (C.offsets i))
        g (hgE (C.offsets i)),
      up_add]
    refine (C.join_dist _ _ _ _).trans ?_
    exact (add_le_add (h₂ _ _ hBD)
      (h₁ _ _ (S.uniform_lines hA hE hi (C.offsets i)))).trans_eq (two_mul d).symm
  have hmain := projected_tower_displacement C hp hd hy hy' hz ht hπ
    hA hE hi g hkeep hback hmove
  rw [C.act_join, hd.output.1 g _ (S.uniform_line_first hA 6), hgL,
    equivariant_fixed_action hz.1 (S.uniform_line_first hE 6) g (hgE 6)] at hmain
  refine additionBound_of_sample C hd.output.1 hz.1
    (S.uniform_lines hA hE hi 6) ?_
  exact hmain.trans_eq (by ring)

-- Project 11 · P.M97183 · lines 177–210
/-- Propagate the addition bound in the second coordinate. -/
theorem tower_second_addition (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (hz : TowerOutput C θ y y' z) (ht : 0 ≤ t)
    (hπ : ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      C.defect (towerCombine C θ y y' E D) ≤ π)
    (h₁ : AdditionBound C y (fun A => l • x A) d)
    (h₂ : AdditionBound C y' (fun A => l • x' A) d) :
    AdditionBound C z q (6 * d + 2 * √(20 * (l : ℝ) * t * π)) := by
  let K := ZMod (p ^ (j + 1))
  obtain ⟨U, hU, _⟩ := S.fresh (K × K) S.constant_local
  let A : Ω → K := fun ω => (U ω).1
  let B : Ω → K := fun ω => (U ω).2
  have hA : S.uniform (pair A B) := hU
  obtain ⟨V, hV, hiV⟩ := S.fresh (K × K) (S.uniform_local hA)
  let E : Ω → K := fun ω => (V ω).1
  let D : Ω → K := fun ω => (V ω).2
  have hE : S.uniform (pair E D) := hV
  have hi' : S.independent (pair E D) (pair A B) := hiV
  have hi := S.independent_symm hi'
  obtain ⟨g, hgE, hgD, hgAB⟩ := S.shear hE hi'
  have hgL : ∀ s : ℤ, line E D s ∘ S.act g = line E D s + line A B s := by
    intro s
    rw [S.act_line, hgE, hgD, line_add]
  have hgA : ∀ s : ℤ, line A B s ∘ S.act g = line A B s :=
    fun s => S.fixed_of_determined g hgAB (line_determined A B s)
  have hgB := S.fixed_of_determined g hgAB (determined_right A B)
  have hpart : pair (line A B 6) (line E D 6) ∘ S.act g =
      pair (line A B 6) (line E D 6 + line A B 6) := by
    rw [S.act_pair, hgA, hgL]
  have hkeep : Determined (pair (line A B 6) (line E D 6) ∘ S.act g)
      (pair (line A B 6) (line E D 6)) := by
    rw [hpart]
    exact shear_right_determined _ _
  have hback : Determined (pair (line A B 6) (line E D 6))
      (pair (line A B 6) (line E D 6) ∘ S.act g) := by
    rw [hpart]
    exact shear_right_inverse_determined _ _
  have hB := (S.uniform_pair.mp hA).2.1
  have hD := (S.uniform_pair.mp hE).2.1
  have hDB := S.uniform_pair_reduce (p := p) (j := j) (A := D) (B := B)
    (S.uniform_pair.mpr
      ⟨hD, hB, S.independent_mono hi' (determined_right E D) (determined_right A B)⟩)
  have hmove : ∀ i : Fin 3,
      dist (g • C.join (C.join (l • up x' B) (up y' D))
        (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i)))))
        (C.join (C.join (l • up x' B) (up y' D))
          (C.join (l • x (line A B (C.offsets i))) (y (line E D (C.offsets i))))) ≤
        2 * d := by
    intro i
    rw [C.act_join, C.act_join, C.act_join, C.act_scale, C.act_scale,
      equivariant_fixed_action
        (equivariant_up (p := p) (j := j) hd.lower.1) hB g hgB,
      equivariant_fixed_action hd.upper.1 (S.uniform_line_first hA (C.offsets i))
        g (hgA (C.offsets i)),
      equivariant_up (p := p) (j := j) hy' g D hD,
      hy g _ (S.uniform_line_first hE (C.offsets i)),
      hgD, hgL, up_add]
    refine (C.join_dist _ _ _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [C.join_comm (l • up x' B) _, C.join_comm (l • up x' B) _]
      exact h₂ _ _ hDB
    · rw [C.join_comm (l • x (line A B (C.offsets i))) _,
        C.join_comm (l • x (line A B (C.offsets i))) _]
      exact h₁ _ _ (S.uniform_lines hE hA hi' (C.offsets i))
  have hmain := projected_tower_displacement C hp hd hy hy' hz ht hπ
    hA hE hi g hkeep hback hmove
  rw [C.act_join,
    equivariant_fixed_action hd.output.1 (S.uniform_line_first hA 6) g (hgA 6),
    hz.1 g _ (S.uniform_line_first hE 6), hgL,
    C.join_comm (q (line A B 6)) _, C.join_comm (q (line A B 6)) _] at hmain
  refine additionBound_of_sample C hz.1 hd.output.1
    (S.uniform_lines hE hA hi' 6) ?_
  exact hmain.trans_eq (by ring)

-- Project 11 · P.M97183 · lines 115–213
/-- The two directions of tower equivariance. -/
theorem tower_equivariance (hp : 7 ≤ p)
    (hd : TowerStep C l θ R t x x' q)
    (hy : Equivariant (S := S) y) (hy' : Equivariant (S := S) y')
    (hz : TowerOutput C θ y y' z) (ht : 0 ≤ t)
    (hπ : ∀ E D : Ω → ZMod (p ^ (j + 1)), S.uniform (pair E D) →
      C.defect (towerCombine C θ y y' E D) ≤ π) :
    (AdditionBound C (fun A => l • x A) y d →
      AdditionBound C (fun A => l • x' A) y' d →
      AdditionBound C q z (6 * d + 2 * √(20 * (l : ℝ) * t * π))) ∧
    (AdditionBound C y (fun A => l • x A) d →
      AdditionBound C y' (fun A => l • x' A) d →
      AdditionBound C z q (6 * d + 2 * √(20 * (l : ℝ) * t * π))) :=
  ⟨tower_first_addition C hp hd hy hy' hz ht hπ,
    tower_second_addition C hp hd hy hy' hz ht hπ⟩

/-! ## Adjacent-level estimates -/

/-- Numerical hypotheses used in the adjacent-level argument. -/
structure AdjacentParameters (p n : ℕ) (l : ℝ≥0) (t J : ℝ) : Prop where
  log_bound : (n : ℝ) * Real.log p ≤ t ^ 2
  time_lower : 4 ≤ t
  time_upper : t ^ 2 ≤ J
  entropy_bound :
    (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1

variable {n Q : ℕ} [NeZero Q] {J : ℝ}

-- Project 11 · P.M14952 · lines 11–17
/-- The noise size at every level up to `n` is at most `t`. -/
theorem level_noise_size (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    {E : Ω → ZMod (p ^ j)} (hE : S.uniform E) :
    C.size (C.noise E) ≤ t := by
  refine (C.noise_size hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : 0 ≤ t := by nlinarith [hN.time_lower]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  calc
    √((j : ℝ) * Real.log p) ≤ √(t ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact (mul_le_mul_of_nonneg_right
        (show (j : ℝ) ≤ n by exact_mod_cast hj) hp).trans hN.log_bound
    _ = t := Real.sqrt_sq ht

-- Project 11 · P.M14952 · lines 19–48
/-- A mismatch probability of at most `J⁻³` costs at most one unit
after radial scaling. -/
theorem product_noise_distance (hN : AdjacentParameters p n l t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J)
    {U U' : Ω → ZMod (p ^ j) × ZMod Q}
    (hU : S.uniform U) (hU' : S.uniform U')
    (hpr : S.probability (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) :
    (l : ℝ) * dist (C.noise U) (C.noise U') ≤ 1 := by
  have hJ : 16 ≤ J := by
    nlinarith [hN.time_lower, hN.time_upper]
  have hJpos : 0 < J := by nlinarith
  have hε : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hinv : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJ
  have hsmall : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have hzero : 0 ≤ J⁻¹ := by positivity
    have hone : J⁻¹ ≤ 1 := by nlinarith
    have hsquare : J⁻¹ ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hone hzero]
    nlinarith [mul_le_mul_of_nonneg_right hsquare hzero]
  have hdist := C.noise_continuity hU hU' hpr hε hsmall
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have hcard :
      Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    have hpj : ((p ^ j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast pow_ne_zero j (NeZero.ne p)
    have hQne : (Q : ℝ) ≠ 0 := by
      exact_mod_cast NeZero.ne Q
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul hpj hQne, Nat.cast_pow, Real.log_pow]
    nlinarith [hN.log_bound, hN.time_upper,
      mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have hent : Real.binEntropy (J⁻¹ ^ 3) ≤
      Real.binEntropy (2 * J⁻¹ ^ 3) := by
    exact Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hε, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have hroot :
      √(Real.binEntropy (J⁻¹ ^ 3) +
        J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hcard hε]
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  refine (mul_le_mul_of_nonneg_left hdist hl).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 4)) hl).trans
      hN.entropy_bound

-- Project 11 · P.M14952 · lines 50–60
/-- Regroup the noise from an independent auxiliary observation. -/
theorem adjacent_interchange {Δ Γ : Type} {q₀ : LevelMap Ω F p j}
    (hq : RegularMap C q₀) (l : ℝ≥0)
    {A B : Ω → ZMod (p ^ j)} {K : Ω → Δ} {V : Ω → Γ}
    (hAB : S.uniform (pair A B)) (hK : S.independent (pair A B) K)
    (hlocal : S.localObs K) (hV : Determined V K) {a : F} (ha : C.fixed K a) :
    C.join (C.join (q₀ B) (l • C.noise (A + B)))
      (C.join a (l • C.noise V)) =
    C.join (C.join (q₀ B) a) (l • C.noise (pair (A + B) V)) := by
  have hB := (S.uniform_pair.mp hAB).2.1
  obtain ⟨hsum, hi⟩ := S.uniform_add hAB
  have hK' := S.independent_mono hK
    (shear_left_determined A B) (determined_refl K)
  have hVlocal := S.local_mono hlocal hV
  have hsumlocal := S.uniform_local hsum
  have hsumV := S.independent_mono hK' (determined_left (A + B) B) hV
  rw [C.join_comm (q₀ B) (l • C.noise (A + B)),
    C.join_comm a (l • C.noise V),
    C.interchange hi hK'
      (C.regular_scale (C.noise_regular hsumlocal) l)
      (C.fixed_scale (C.noise_fixed hsumlocal) l)
      (hq.2 B hB) (equivariant_fixed C hq.1 hB)
      (C.fixed_scale (C.fixed_mono (C.noise_fixed hVlocal) hV) l) ha,
    C.noise_pair hsumV, C.scale_join]

/-- Add the canonical integer representative of a residue to an observation
in another residue ring. -/
def translate {k Q : ℕ} (X : Ω → ZMod Q) (E : Ω → ZMod k) : Ω → ZMod Q :=
  fun ω => X ω + ((E ω).val : ZMod Q)

/-- The integer correction used to couple the two adjacent observations. -/
def correction {k : ℕ} (u : (ZMod k × ZMod k) × ZMod k) : ℤ :=
  ((u.1.1 + u.1.2).val : ℤ) + (u.2.val : ℤ) -
    ((u.2 + u.1.1).val : ℤ)

-- Project 11 · P.M14952 · lines 106–120
theorem correction_bound {k : ℕ} [NeZero k] {m : ℝ}
    (hm : 2 * (k : ℝ) ≤ m) (a b e : ZMod k) :
    |(correction ((a, b), e) : ℝ)| ≤ m := by
  have h₁ : ((a + b).val : ℝ) < k := by
    exact_mod_cast (a + b).val_lt
  have h₂ : (e.val : ℝ) < k := by
    exact_mod_cast e.val_lt
  have h₃ : ((e + a).val : ℝ) < k := by
    exact_mod_cast (e + a).val_lt
  have h₄ : (0 : ℝ) ≤ (a + b).val := Nat.cast_nonneg _
  have h₅ : (0 : ℝ) ≤ e.val := Nat.cast_nonneg _
  have h₆ : (0 : ℝ) ≤ (e + a).val := Nat.cast_nonneg _
  simp only [correction, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  rw [abs_le]
  constructor <;> nlinarith

-- Project 11 · P.M14952 · lines 121–124
/-- The correction reduces to the second coordinate. -/
theorem correction_cast {k : ℕ} [NeZero k] (a b e : ZMod k) :
    (correction ((a, b), e) : ZMod k) = b := by
  simp only [correction, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  ring

theorem correction_observation {k : ℕ} [NeZero k] (A B E : Ω → ZMod k) :
    (fun ω => (correction (pair (pair A B) E ω) : ZMod k)) = B := by
  funext ω
  exact correction_cast (A ω) (B ω) (E ω)

/-- The translated observation after applying the integer correction. -/
def correctedTranslate {k Q : ℕ} (X : Ω → ZMod Q)
    (A B E : Ω → ZMod k) : Ω → ZMod Q :=
  fun ω => X ω +
    ((correction (pair (pair A B) E ω) + ((E ω + A ω).val : ℤ) : ℤ) : ZMod Q)

-- Project 11 · P.M14952 · lines 154–158
theorem correctedTranslate_eq {k Q : ℕ} (X : Ω → ZMod Q)
    (A B E : Ω → ZMod k) (ω : Ω) :
    correctedTranslate X A B E ω =
      translate X E ω + ((A ω + B ω).val : ZMod Q) := by
  simp only [correctedTranslate, correction, pair, translate]
  push_cast
  ring

-- Project 11 · P.M14952 · lines 159–172
/-- The correction preserves the partition generated by the product
observation. -/
theorem corrected_noise_eq {k Q : ℕ} (X : Ω → ZMod Q)
    (A B E : Ω → ZMod k) :
    C.noise (pair (A + B) (correctedTranslate X A B E)) =
      C.noise (pair (A + B) (translate X E)) := by
  apply C.noise_congr
  · intro ω ω' e
    have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
    have e₂ : translate X E ω = translate X E ω' := congrArg Prod.snd e
    refine Prod.ext e₁ ?_
    change correctedTranslate X A B E ω = correctedTranslate X A B E ω'
    rw [correctedTranslate_eq, correctedTranslate_eq, e₁, e₂]
  · intro ω ω' e
    have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
    have e₂ : correctedTranslate X A B E ω =
        correctedTranslate X A B E ω' := congrArg Prod.snd e
    rw [correctedTranslate_eq, correctedTranslate_eq, e₁] at e₂
    exact Prod.ext e₁ (add_right_cancel e₂)

/-- A translated uniform residue remains independent of the observation
that determines the translation. -/
theorem uniform_translate {k Q : ℕ} [NeZero Q] {α : Type}
    {X : Ω → ZMod Q} {E : Ω → ZMod k} {K : Ω → α}
    (hX : S.uniform X) (hi : S.independent X K) (hE : Determined E K) :
    S.uniform (translate X E) ∧ S.independent (translate X E) K := by
  let D : Ω → ZMod Q := fun ω => ((E ω).val : ZMod Q)
  have hD : Determined D K := by
    intro ω ω' e
    dsimp only [D]
    rw [hE ω ω' e]
  exact S.uniform_shift hX hi hD

theorem translate_determined {k Q : ℕ} {Δ : Type}
    (f : Δ → ZMod Q) (Z : Ω → Δ) (E : Ω → ZMod k) :
    Determined (translate (f ∘ Z) E) (pair Z E) := by
  intro ω ω' e
  have e₁ : Z ω = Z ω' := congrArg Prod.fst e
  have e₂ : E ω = E ω' := congrArg Prod.snd e
  simp only [translate, Function.comp_apply, e₁, e₂]

theorem uniform_corrected_translate {k Q : ℕ} [NeZero Q]
    {X : Ω → ZMod Q} {A B E : Ω → ZMod k}
    (hX : S.uniform X) (hi : S.independent X (pair (pair A B) E)) :
    S.uniform (correctedTranslate X A B E) ∧
      S.independent (correctedTranslate X A B E) (pair (pair A B) E) := by
  let f : (ZMod k × ZMod k) × ZMod k → ZMod Q :=
    fun u => ((correction u + ((u.2 + u.1.1).val : ℤ) : ℤ) : ZMod Q)
  exact S.uniform_shift hX hi (determined_comp f (pair (pair A B) E))

/-- The auxiliary data for the adjacent-level comparison. -/
structure AdjacentInput {Δ : Type} (Z : Ω → Δ) (f : Δ → ZMod Q)
    (a : F) (p j : ℕ) (m J : ℝ) : Prop where
  localObs : S.localObs Z
  fixed : C.fixed Z a
  uniform : S.uniform (f ∘ Z)
  size : 2 * ((p ^ j : ℕ) : ℝ) ≤ m
  log_bound : Real.log Q ≤ J

/-- The projected filtration associated with the translated observation. -/
def AdjacentOutput {Δ : Type} (Z : Ω → Δ) (f : Δ → ZMod Q)
    (a : F) (l : ℝ≥0) (Y : LevelMap Ω F p j) : Prop :=
  Equivariant (S := S) Y ∧
    ∀ E : Ω → ZMod (p ^ j), S.uniform E → S.independent E Z →
      Y E = C.project E (C.join a (l • C.noise (translate (f ∘ Z) E)))

/-- The averaged lower filtration and its projection formula. -/
def AveragedMap (l : ℝ≥0) (q₀ M : LevelMap Ω F p j) : Prop :=
  RegularMap C M ∧
    ∀ A B : Ω → ZMod (p ^ j), S.uniform (pair A B) →
      M A = C.project A (C.join (q₀ B) (l • C.noise (A + B)))

/-- The symmetry supplied by the bounded integer-shift construction. -/
def ShiftCoupling {Δ : Type} (Z : Ω → Δ) (f : Δ → ZMod Q)
    (a : F) (q₀ : LevelMap Ω F p j) (m J d : ℝ) : Prop :=
  ∀ {α : Type} (K : Ω → α) (r : α → ℤ),
    S.independent K Z → (∀ ω : Ω, |(r (K ω) : ℝ)| ≤ m) →
    S.uniform (fun ω => (r (K ω) : ZMod (p ^ j))) →
    ∃ g : G, K ∘ S.act g = K ∧
      S.probability (fun ω =>
        (f ∘ Z) (S.act g ω) ≠ (f ∘ Z) ω + (r (K ω) : ZMod Q)) ≤ J⁻¹ ^ 3 ∧
      dist (C.join (g • a) (q₀ (fun ω => (r (K ω) : ZMod (p ^ j)))))
        (C.join a (q₀ (fun ω => (r (K ω) : ZMod (p ^ j))))) ≤ d

-- Project 11 · P.M14952 · lines 81–93
/-- Size and regularity of the unprojected lower filtration. -/
theorem adjacent_base_bounds {ρ : ℝ≥0} {q₀ : LevelMap Ω F p j}
    (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    (hq : RegularMap C q₀) (hρ : 1 ≤ ρ)
    (hsize : ∀ B : Ω → ZMod (p ^ j), S.uniform B →
      C.size (q₀ B) ≤ 2 * (ρ : ℝ) * l * t)
    {A B : Ω → ZMod (p ^ j)} (hAB : S.uniform (pair A B)) :
    C.fixed (pair A B) (C.join (q₀ B) (l • C.noise (A + B))) ∧
    C.regular (C.join (q₀ B) (l • C.noise (A + B))) ∧
    C.size (C.join (q₀ B) (l • C.noise (A + B))) ≤
      3 * (ρ : ℝ) * l * t := by
  have hB := (S.uniform_pair.mp hAB).2.1
  obtain ⟨hsum, hi⟩ := S.uniform_add hAB
  have hlocal := S.uniform_local hsum
  have hqfix := equivariant_fixed C hq.1 hB
  have hnoise := C.fixed_scale (C.noise_fixed hlocal) l
  refine ⟨C.fixed_join (C.fixed_mono hqfix (determined_right A B))
    (C.fixed_mono hnoise (add_determined A B)), ?_, ?_⟩
  · exact C.regular_join (S.independent_symm hi) (hq.2 B hB) hqfix hnoise
      (C.regular_scale (C.noise_regular hlocal) l)
  · refine (C.join_size _ _).trans ?_
    rw [C.scale_size]
    have h₁ := hsize B hB
    have h₂ := level_noise_size C hN hj hsum
    have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
    have ht : 0 ≤ t := by nlinarith [hN.time_lower]
    have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl,
      mul_le_mul_of_nonneg_right hρ' (mul_nonneg hl ht)]

-- Project 11 · P.M14952 · lines 94–105
/-- Compare a joint projection with the two separate projections. -/
theorem adjacent_projection_error {Δ : Type} {ρ : ℝ≥0} {m ν : ℝ}
    {Z : Ω → Δ} {f : Δ → ZMod Q} {a : F}
    {q₀ M Y : LevelMap Ω F p j}
    (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    (hS : AdjacentInput C Z f a p j m J)
    (hY : AdjacentOutput C Z f a l Y)
    (hq : RegularMap C q₀) (hρ : 1 ≤ ρ)
    (hsize : ∀ B : Ω → ZMod (p ^ j), S.uniform B →
      C.size (q₀ B) ≤ 2 * (ρ : ℝ) * l * t)
    (hM : AveragedMap C l q₀ M)
    (hν : ∀ E : Ω → ZMod (p ^ j), S.uniform E → C.defect (Y E) ≤ ν)
    {A B E : Ω → ZMod (p ^ j)}
    (hAB : S.uniform (pair A B)) (hE : S.uniform E)
    (hi : S.independent E Z)
    (hjoint : S.independent (pair A B) (pair Z E)) :
    dist
      (C.project (pair A E)
        (C.join (C.join (q₀ B) a)
          (l • C.noise (pair (A + B) (translate (f ∘ Z) E)))))
      (C.join (M A) (Y E)) ≤ √(6 * (ρ : ℝ) * l * t * ν) := by
  have hA := (S.uniform_pair.mp hAB).1
  obtain ⟨hfix, hreg, hbound⟩ :=
    adjacent_base_bounds C hN hj hq hρ hsize hAB
  have hlocal := S.local_pair hS.localObs (S.uniform_local hE)
  have hV := translate_determined f Z E
  have ha := C.fixed_mono hS.fixed (determined_left Z E)
  have hnoise := C.fixed_mono (C.noise_fixed (S.local_mono hlocal hV)) hV
  have hy := C.fixed_join ha (C.fixed_scale hnoise l)
  have hproj := hM.2 A B hAB
  have houtput := hY.2 E hE hi
  have hregular :
      C.regular (C.project A (C.join (q₀ B) (l • C.noise (A + B)))) := by
    rw [← hproj]
    exact hM.1.2 A hA
  have hdefect :
      C.defect (C.project E
        (C.join a (l • C.noise (translate (f ∘ Z) E)))) ≤ ν := by
    rw [← houtput]
    exact hν E hE
  have h := C.project_error hjoint (determined_left A B) (determined_right Z E)
    hfix hy hreg hregular hbound hdefect
  rw [adjacent_interchange C hq l hAB hjoint hlocal hV ha,
    ← hproj, ← houtput,
    show 2 * (3 * (ρ : ℝ) * l * t) * ν =
      6 * (ρ : ℝ) * l * t * ν by ring] at h
  exact h

-- Project 11 · P.M14952 · lines 125–153
/-- The bounded correction gives a product-noise comparison. -/
theorem adjacent_corrected_distance {Δ : Type} {m : ℝ}
    {Z : Ω → Δ} {f : Δ → ZMod Q} {a : F}
    {A B E : Ω → ZMod (p ^ j)}
    (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    (hS : AdjacentInput C Z f a p j m J)
    (hAB : S.uniform (pair A B))
    (hi : S.independent (pair (pair A B) E) Z)
    (g : G) (hfix : pair (pair A B) E ∘ S.act g = pair (pair A B) E)
    (hpr : S.probability (fun ω =>
      (f ∘ Z) (S.act g ω) ≠ (f ∘ Z) ω +
        (correction (pair (pair A B) E ω) : ZMod Q)) ≤ J⁻¹ ^ 3) :
    (l : ℝ) * dist
      (C.noise (pair (A + B) (translate (f ∘ Z) (E + A)) ∘ S.act g))
      (C.noise (pair (A + B) (correctedTranslate (f ∘ Z) A B E))) ≤ 1 := by
  have hX := S.independent_mono (S.independent_symm hi)
    (determined_comp f Z) (determined_refl (pair (pair A B) E))
  have hsum := (S.uniform_add hAB).1
  have hC := (add_determined A B).trans (determined_left (pair A B) E)
  have hA := (determined_left A B).trans (determined_left (pair A B) E)
  have hE := determined_right (pair A B) E
  have hEA := (add_determined E A).trans (hE.pair hA)
  obtain ⟨hu₁, hi₁⟩ := uniform_translate hS.uniform hX hEA
  obtain ⟨hu₃, hi₃⟩ := uniform_corrected_translate hS.uniform hX
  have hU : S.uniform (pair (A + B) (translate (f ∘ Z) (E + A))) :=
    S.uniform_pair.mpr
      ⟨hsum, hu₁, S.independent_symm
        (S.independent_mono hi₁ (determined_refl _) hC)⟩
  have hU' : S.uniform (pair (A + B) (correctedTranslate (f ∘ Z) A B E)) :=
    S.uniform_pair.mpr
      ⟨hsum, hu₃, S.independent_symm
        (S.independent_mono hi₃ (determined_refl _) hC)⟩
  refine product_noise_distance C hN hj hS.log_bound (S.uniform_act hU g) hU' ?_
  refine (S.probability_mono ?_).trans hpr
  intro ω hne heq
  apply hne
  have e₁ := congrFun (S.fixed_of_determined g hfix hC) ω
  have e₂ := congrFun (S.fixed_of_determined g hfix hEA) ω
  change (A + B) (S.act g ω) = (A + B) ω at e₁
  change (E + A) (S.act g ω) = (E + A) ω at e₂
  refine Prod.ext e₁ ?_
  change translate (f ∘ Z) (E + A) (S.act g ω) =
    correctedTranslate (f ∘ Z) A B E ω
  unfold translate correctedTranslate
  rw [heq, e₂]
  simp only [Pi.add_apply, Int.cast_add, Int.cast_natCast]
  ring

-- Project 11 · P.M14952 · lines 173–183
/-- The correction costs `d` in the fixed component and one unit in
the scaled noise component. -/
theorem adjacent_middle_distance {Δ : Type} {m : ℝ}
    {Z : Ω → Δ} {f : Δ → ZMod Q} {a : F}
    {q₀ : LevelMap Ω F p j} {A B E : Ω → ZMod (p ^ j)}
    (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    (hS : AdjacentInput C Z f a p j m J)
    (hq : RegularMap C q₀) (hAB : S.uniform (pair A B))
    (hi : S.independent (pair (pair A B) E) Z)
    (hH : ShiftCoupling C Z f a q₀ m J d) :
    dist
      (C.project (pair A E)
        (C.join (C.join (q₀ B) a)
          (l • C.noise (pair (A + B) (translate (f ∘ Z) (E + A))))))
      (C.project (pair A E)
        (C.join (C.join (q₀ B) a)
          (l • C.noise (pair (A + B) (translate (f ∘ Z) E))))) ≤ d + 1 := by
  have hB := (S.uniform_pair.mp hAB).2.1
  have hbound : ∀ ω : Ω,
      |(correction (pair (pair A B) E ω) : ℝ)| ≤ m :=
    fun ω => correction_bound hS.size (A ω) (B ω) (E ω)
  have hcast := correction_observation A B E
  obtain ⟨g, hfix, hpr, hmove⟩ :=
    hH (pair (pair A B) E) correction hi hbound (by rw [hcast]; exact hB)
  rw [hcast] at hmove
  have hgB := S.fixed_of_determined g hfix
    ((determined_right A B).trans (determined_left (pair A B) E))
  have hgAE := S.fixed_of_determined g hfix
    (((determined_left A B).trans (determined_left (pair A B) E)).pair
      (determined_right (pair A B) E))
  have hnoise := adjacent_corrected_distance C hN hj hS hAB hi g hfix hpr
  rw [corrected_noise_eq] at hnoise
  have hX := S.independent_mono (S.independent_symm hi)
    (determined_comp f Z) (determined_refl (pair (pair A B) E))
  have hEA := (add_determined E A).trans
    ((determined_right (pair A B) E).pair
      ((determined_left A B).trans (determined_left (pair A B) E)))
  obtain ⟨hu, hiu⟩ := uniform_translate hS.uniform hX hEA
  have hC := (add_determined A B).trans (determined_left (pair A B) E)
  have hU : S.uniform (pair (A + B) (translate (f ∘ Z) (E + A))) :=
    S.uniform_pair.mpr
      ⟨(S.uniform_add hAB).1, hu,
        S.independent_symm (S.independent_mono hiu (determined_refl _) hC)⟩
  let b₁ := C.join (C.join (q₀ B) a)
    (l • C.noise (pair (A + B) (translate (f ∘ Z) (E + A))))
  let b₂ := C.join (C.join (q₀ B) a)
    (l • C.noise (pair (A + B) (translate (f ∘ Z) E)))
  have hmiddle : dist (g • b₁) b₂ ≤ d + 1 := by
    dsimp only [b₁, b₂]
    rw [C.act_join, C.act_join, equivariant_fixed_action hq.1 hB g hgB,
      C.act_scale, C.noise_act (S.uniform_local hU)]
    refine (C.join_dist _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [C.join_comm (q₀ B) (g • a), C.join_comm (q₀ B) a]
      exact hmove
    · rw [C.scale_dist]
      exact hnoise
  have hproject : C.project (pair A E) (g • b₁) =
      C.project (pair A E) b₁ := by
    have h := C.project_act (pair A E) b₁ g
    rw [hgAE, C.fixed_act (C.project_fixed (pair A E) b₁) g hgAE] at h
    exact h.symm
  have h := (C.project_dist (pair A E) (g • b₁) b₂).trans hmiddle
  rw [hproject] at h
  exact h

-- Project 11 · P.M14952 · lines 62–206
/-- The adjacent-level addition bound. The two projection errors contribute
twice the square-root term. The coupling contributes `d + 1`. -/
theorem adjacent_level_distance {Δ : Type} {ρ : ℝ≥0} {m ν : ℝ}
    {Z : Ω → Δ} {f : Δ → ZMod Q} {a : F}
    {q₀ M Y : LevelMap Ω F p j}
    (hN : AdjacentParameters p n l t J) (hj : j ≤ n)
    (hS : AdjacentInput C Z f a p j m J)
    (hY : AdjacentOutput C Z f a l Y)
    (hq : RegularMap C q₀) (hρ : 1 ≤ ρ)
    (hsize : ∀ B : Ω → ZMod (p ^ j), S.uniform B →
      C.size (q₀ B) ≤ 2 * (ρ : ℝ) * l * t)
    (hM : AveragedMap C l q₀ M)
    (hH : ShiftCoupling C Z f a q₀ m J d)
    (hν : ∀ E : Ω → ZMod (p ^ j), S.uniform E → C.defect (Y E) ≤ ν) :
    AdditionBound C Y M (d + 1 + 2 * √(6 * (ρ : ℝ) * l * t * ν)) := by
  obtain ⟨E, hE, hiE⟩ := S.fresh (ZMod (p ^ j)) hS.localObs
  obtain ⟨U, hU, hiU⟩ :=
    S.fresh (ZMod (p ^ j) × ZMod (p ^ j))
      (S.local_pair (S.uniform_local hE) hS.localObs)
  let A : Ω → ZMod (p ^ j) := fun ω => (U ω).1
  let B : Ω → ZMod (p ^ j) := fun ω => (U ω).2
  have hAB : S.uniform (pair A B) := hU
  have hi : S.independent (pair A B) (pair E Z) := hiU
  have hA := (S.uniform_pair.mp hAB).1
  obtain ⟨hiABE, hiEAB⟩ := S.independent_exchange hi hiE
  have hiABZ := S.independent_mono hi (determined_refl (pair A B))
    (determined_right E Z)
  have hAdet := (determined_left A B).trans (determined_left (pair A B) Z)
  obtain ⟨hEA, hiEA⟩ := S.uniform_shift hE hiEAB hAdet
  have hiEAZ := S.independent_mono hiEA
    (determined_refl (E + A)) (determined_right (pair A B) Z)
  have hiABEA := (S.independent_exchange hiEA hiABZ).2
  have hiABZEA := S.independent_mono hiABEA (determined_refl (pair A B))
    ((determined_right (E + A) Z).pair (determined_left (E + A) Z))
  have hiABZE := S.independent_mono hi (determined_refl (pair A B))
    ((determined_right E Z).pair (determined_left E Z))
  have hpairEA : S.uniform (pair E A) :=
    S.uniform_pair.mpr
      ⟨hE, hA, S.independent_symm
        (S.independent_mono hi (determined_left A B) (determined_left E Z))⟩
  have h₁ := adjacent_projection_error C hN hj hS hY hq hρ hsize hM hν
    hAB hEA hiEAZ hiABZEA
  have h₂ := adjacent_projection_error C hN hj hS hY hq hρ hsize hM hν
    hAB hE hiE hiABZE
  rw [C.project_congr (shear_right_determined A E)
    (shear_right_inverse_determined A E)] at h₁
  have hmid := adjacent_middle_distance C hN hj hS hq hAB hiABE hH
  refine additionBound_of_sample C hY.1 hM.1.1 hpairEA ?_
  rw [C.join_comm (Y (E + A)) (M A), C.join_comm (Y E) (M A)]
  rw [dist_comm] at h₁
  have htriangle := dist_triangle4
    (C.join (M A) (Y (E + A)))
    (C.project (pair A E)
      (C.join (C.join (q₀ B) a)
        (l • C.noise (pair (A + B) (translate (f ∘ Z) (E + A))))))
    (C.project (pair A E)
      (C.join (C.join (q₀ B) a)
        (l • C.noise (pair (A + B) (translate (f ∘ Z) E)))))
    (C.join (M A) (Y E))
  nlinarith

end RationalAbcReading.Lifts.TowerEquivariance

end
