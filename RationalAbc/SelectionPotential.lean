import RationalAbc.SelectionOrder

/-!
# Controlling the potential of a lattice expression

The rank model keeps the order, numerical rank and the cost and potential
laws used here. The stronger continuity axioms of the original rank
class play no role in these estimates. For a tree with k leaves the
potential is at least −(3k − 2)ε. The upper bound on the other lattice
operation pays for each inductive step.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M01175 · line 25, rank function passed explicitly.
def rel {Λ : Type} [Lattice Λ] (rank : Λ → ℝ) (a b : Λ) : ℝ := rank a - rank (a ⊓ b)

section Model
variable (T : RuleSystem)

-- Project 11 · P.M64596 · lines 23–49
structure RankModel (s : LocalParameters) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [lat : Lattice 𝔏]
  rank : 𝔏 → ℝ
  val : RankAtom T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  cost : Rule T.ι T.V → Factor T.ι T.V → 𝔏 → 𝔏 → ℝ
  io_nonneg : ∀ x x' : LatticeExpression (RankAtom T), 0 ≤ io (x.eval val) (x'.eval val)
  cost_le : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', cost r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * rel rank S S'
  triangle : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', cost r f S S'' ≤ cost r f S S' + cost r f S' S''
  cost_sup : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (RankAtom T)) S, cost r f (x.eval val ⊔ x'.eval val) S ≤
    cost r f (x.eval val) S + cost r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  cost_inf : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (RankAtom T)) S, cost r f S (x.eval val ⊓ x'.eval val) ≤
    cost r f S (x.eval val) + cost r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : LatticeExpression (RankAtom T)), x.All (RankAtom.Bounded T m) → leafCount x ≤ w → Ψ v (x.eval val) ≤ ε
  potential_sum : ∀ v (x x' : LatticeExpression (RankAtom T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  potential_atom : ∀ v a, RankAtom.Bounded T m a → RankAtom.Allowed T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, cost r f (val (point T.dep s ((r.z, true) : Tagged T) {f.ϖ} r.θ))
    (val (point T.dep s (0 : Tagged T) {f.ϖ} (f.g + r.θ))) ≤ ε
  balance : ∀ r ∈ T.rules, ∀ x x' : LatticeExpression (RankAtom T), x.All (RankAtom.Bounded T m) → x'.All (RankAtom.Bounded T m) → x.All (RankAtom.Allowed T (some r.z)) →
    x'.All (RankAtom.Allowed T none) → leafCount x + leafCount x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (cutoff T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * rel rank (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => cost r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] RankModel.lat

-- Project 11 · P.M64596 · lines 69–71
def RankModel.ev {s : LocalParameters} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RankModel T s m dp w ε) (b : Bool)
    (x : LatticeExpression (Constraint T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end Model

variable {T : RuleSystem} {s : LocalParameters} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

-- Project 11 · P.M33973 · lines 12–15
private theorem bounded_part {v : Option T.V} {x : LatticeExpression (RankAtom T)}
    (hx : x.All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T v a)) :
    x.All (RankAtom.Bounded T m) :=
  all_mono hx fun _ h => h.1

-- Project 11 · P.M33973 · lines 17–64
theorem RankModel.potential_lower (L : RankModel T s m dp w ε) (v : Option T.V)
    (x : LatticeExpression (RankAtom T))
    (hx : x.All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T v a))
    (hw : leafCount x ≤ w) :
    -((3 * (leafCount x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val) := by
  induction x with
  | atom a =>
    have := L.potential_atom v a hx.1 hx.2
    simp only [leafCount, LatticeExpression.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : leafCount x + leafCount y ≤ w := hw
    have := L.top v (x ⊓ y) ⟨bounded_part hx, bounded_part hy⟩ hw'
    have := L.potential_sum v x y
    have := L.io_nonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [leafCount, LatticeExpression.eval, eval_inf] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : leafCount x + leafCount y ≤ w := hw
    have := L.top v (x ⊔ y) ⟨bounded_part hx, bounded_part hy⟩ hw'
    have := L.potential_sum v x y
    have := L.io_nonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [leafCount, LatticeExpression.eval, eval_sup] at *
    push_cast
    linarith

theorem RankModel.io_le (L : RankModel T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : LatticeExpression (RankAtom T))
    (hx : x.All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T v a))
    (hx' : x'.All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T v a))
    (hw : leafCount x + leafCount x' ≤ w) :
    L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε := by
  have hsup := L.top v (x ⊔ x') ⟨bounded_part hx, bounded_part hx'⟩ hw
  have hinf := L.top v (x ⊓ x') ⟨bounded_part hx, bounded_part hx'⟩ hw
  have := L.potential_sum v x x'
  have := L.potential_lower v x hx (by omega)
  have := L.potential_lower v x' hx' (by omega)
  have : ((leafCount x : ℝ) + leafCount x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [eval_sup, eval_inf] at hsup hinf
  nlinarith

end Selection

end RationalAbcReading.Preliminary
