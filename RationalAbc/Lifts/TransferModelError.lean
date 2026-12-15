import RationalAbc.Lifts.MetricCone
import Mathlib.Tactic.Ring
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Transfer of model error across an auxiliary shift

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11,
`P.M89353`, lines 8–61.

Given an independent-shift comparison bound `a` between `x` and `y` and
an auxiliary-shift bound `b` on `y`, attaching a fresh independent copy `D`
and applying four triangle steps transfers the bound to `x` with total
error `2 * a + 2 * b`. Commutativity and nonexpansiveness of the box
operation `⊞₂` come directly from `RationalAbc.Lifts.ConeAlgebra`.
-/

noncomputable section

namespace RationalAbcReading.Lifts.TransferModel

open MetricCone

variable {Ω Γ Δ F : Type}
variable [Fintype Γ] [AddCommGroup Γ]
variable [MetricSpace F] [MetricCone F] [HadamardSpace F]

/-- Independence, support, and attachment laws used in `P.M89353`, lines 8–61. -/
structure Model (Ω Γ Δ F : Type) [Fintype Γ] [AddCommGroup Γ]
    [MetricSpace F] [MetricCone F] [HadamardSpace F] where
  uniform : (Ω → Γ) → Prop
  independent : (Ω → Γ) → (Ω → Δ) → Prop
  pairIndependent : (Ω → Γ) → (Ω → Γ) → Prop
  triple : (Ω → Γ) → (Ω → Γ) → (Ω → Δ) → Prop
  supported : (Ω → Δ) → F → Prop
  joint : (Ω → Γ) → (Ω → Δ) → F → Prop
  regular : ((Ω → Γ) → F) → Prop
  equivariant : ((Ω → Γ) → F) → Prop
  fresh : ∀ {E Z}, uniform E → independent E Z → ∃ D, triple E D Z
  firstUniform : ∀ {A D Z}, triple A D Z → uniform A
  secondUniform : ∀ {A D Z}, triple A D Z → uniform D
  secondIndependent : ∀ {A D Z}, triple A D Z → independent D Z
  pair : ∀ {A D Z}, triple A D Z → pairIndependent A D
  left : ∀ {A D Z}, triple A D Z → ∀ g : Γ × Δ → Γ,
    triple (fun ω => A ω + g (D ω, Z ω)) D Z
  right : ∀ {A D Z}, triple A D Z → ∀ f : Δ → Γ,
    triple A (fun ω => D ω + f (Z ω)) Z
  supportFirst : ∀ {x A Z}, equivariant x → uniform A → joint A Z (x A)
  supportSecond : ∀ {A Z z}, supported Z z → joint A Z z
  supportShift : ∀ {x E Z}, equivariant x → uniform E → independent E Z →
    ∀ f : Δ → Γ, joint E Z (x (fun ω => E ω + f (Z ω)))
  supportBox : ∀ {A Z u q}, joint A Z u → joint A Z q → joint A Z (u ⊞₂ q)
  attach : ∀ {y A D Z u q}, triple A D Z → regular y →
    joint A Z u → joint A Z q →
    dist (y D ⊞₂ u) (y D ⊞₂ q) = dist u q ∧
    y D ⊞₂ (u ⊞₂ q) = (y D ⊞₂ u) ⊞₂ q

variable (M : Model Ω Γ Δ F)

/-- Error bound for an independent uniform shift (`P.M89353`, lines 20–26). -/
def ShiftError (a : ℝ) (x y : (Ω → Γ) → F) : Prop :=
  ∀ A D : Ω → Γ, M.pairIndependent A D →
    dist (x (fun ω => A ω + D ω) ⊞₂ y D) (x A ⊞₂ y D) ≤ a

/-- Error bound for a shift determined by the auxiliary variable (`P.M89353`, lines 28–34). -/
def ModelError (b : ℝ) (y : (Ω → Γ) → F)
    (Z : Ω → Δ) (f : Δ → Γ) (z : F) : Prop :=
  ∀ D : Ω → Γ, M.uniform D → M.independent D Z →
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ z) (y D ⊞₂ z) ≤ b

private theorem dist_box_right_le (u q r : F) :
    dist (u ⊞₂ r) (q ⊞₂ r) ≤ dist u q :=
  (dist_box_le u r q r).trans_eq (by rw [dist_self, add_zero])

variable {x y : (Ω → Γ) → F}
variable {A D E : Ω → Γ} {Z : Ω → Δ}
variable {f : Δ → Γ} {z : F} {a b : ℝ}

-- Project 11 · P.M89353 · lines 9–18
/-- Reassociate the independent factor `y D` into either slot of `x A ⊞₂ z`. -/
theorem box_reassociate
    (hx : M.equivariant x) (hy : M.regular y)
    (hz : M.supported Z z) (t : M.triple A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧
    y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := M.supportFirst (Z := Z) hx (M.firstUniform t)
  have fz := M.supportSecond (A := A) hz
  exact ⟨by rw [(M.attach t hy fx fz).2, box_comm (y D) (x A)],
    by rw [box_comm (x A) z, (M.attach t hy fz fx).2]⟩

-- Project 11 · P.M89353 · lines 20–26
/-- Bound the distance after shifting the input of `x` by the independent copy `D`. -/
theorem first_shift_dist
    (hx : M.equivariant x) (hy : M.regular y)
    (hz : M.supported Z z) (h : ShiftError M a x y)
    (t : M.triple A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z))
      (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(box_reassociate M hx hy hz (M.left t Prod.fst)).1,
    (box_reassociate M hx hy hz t).1]
  exact (dist_box_right_le _ _ _).trans (h _ _ (M.pair t))

-- Project 11 · P.M89353 · lines 28–34
/-- Bound the distance after shifting the independent copy `D` by `f ∘ Z`. -/
theorem second_shift_dist
    (hx : M.equivariant x) (hy : M.regular y)
    (hz : M.supported Z z) (h : ModelError M b y Z f z)
    (t : M.triple A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z))
      (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(box_reassociate M hx hy hz (M.right t f)).2,
    (box_reassociate M hx hy hz t).2]
  exact (dist_box_right_le _ _ _).trans
    (h _ (M.secondUniform t) (M.secondIndependent t))

-- Project 11 · P.M89353 · lines 36–61
/-- Transfer the auxiliary shift estimate from `y` to `x` via four triangle steps,
incurring total error `2 * a + 2 * b`. -/
theorem transfer_model_error
    (hx : M.equivariant x) (hy : M.regular y)
    (hz : M.supported Z z) (h : ShiftError M a x y)
    (h' : ModelError M b y Z f z)
    (hE : M.uniform E) (hi : M.independent E Z) :
    dist (x (fun ω => E ω + f (Z ω)) ⊞₂ z) (x E ⊞₂ z) ≤
      2 * a + 2 * b := by
  obtain ⟨D, t⟩ := M.fresh hE hi
  have rearrange :
      (fun ω => E ω + f (Z ω) + D ω) =
        fun ω => E ω + (D ω + f (Z ω)) := by
    funext ω
    abel
  have f₁ : M.joint E Z (x (fun ω => E ω + f (Z ω))) :=
    M.supportShift hx hE hi f
  have f₂ : M.joint E Z (x E) :=
    M.supportFirst hx hE
  have fz := M.supportSecond (A := E) hz
  rw [← (M.attach t hy (M.supportBox f₁ fz) (M.supportBox f₂ fz)).1]
  have s₁ :
      dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
        (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    first_shift_dist M hx hy hz h (M.left t fun q => f q.2)
  have s₂ :
      dist (y (fun ω => D ω + f (Z ω)) ⊞₂
        (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
        (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    second_shift_dist M hx hy hz h'
      (M.left (M.left t fun q => f q.2) Prod.fst)
  have s₃ :
      dist (y (fun ω => D ω + f (Z ω)) ⊞₂
        (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    first_shift_dist M hx hy hz h (M.right t f)
  have s₄ := second_shift_dist M hx hy hz h' t
  rw [rearrange] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  have triangle₁ := dist_triangle4
    (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂
      (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
  have triangle₂ := dist_triangle
    (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z))
  linarith only [s₁, s₂, s₃, s₄, triangle₁, triangle₂]

end RationalAbcReading.Lifts.TransferModel
