import RationalAbc.SelectionAtoms

/-!
# Forgetting the tag after reduction

The two tags on a vertex are indistinguishable after reduction modulo pⁿ.
The shared box and margin are based at zero, so the point map must send
the tagged origin to zero. Compatibility at the origin ensures exactly
this because the denominator exponent there is zero.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M38138 · line 41
def RankConstraint.map {ι : Type} {dep : ι → ℕ} {V V' : Type} (f : V → V')
    (x : RankConstraint dep V) : RankConstraint dep V' := ⟨f x.y, x.s, x.t, x.β⟩

section Maps
-- Project 11 · P.M36813 · lines 15–37
variable {α β : Type}

private theorem map_inf (g : α → β) (x y : LatticeExpression α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem map_sup (g : α → β) (x y : LatticeExpression α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem map_atom (g : α → β) (a : α) : (LatticeExpression.atom a).map g = LatticeExpression.atom (g a) := rfl

private theorem map_meet (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (meetList x₀ l).map g = meetList (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.inf (y.map g)) ih

private theorem map_join (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.joinList x₀ l).map g = LatticeExpression.joinList (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.sup (y.map g)) ih

private theorem map_bind {γ : Type} (g : α → LatticeExpression β) (h : β → γ) (x : LatticeExpression α) :
    (x.bind g).map h = x.bind fun a => (g a).map h :=
  by
    induction x with
    | atom a => rfl
    | sup x y ih ih' => exact congrArg₂ LatticeExpression.sup ih ih'
    | inf x y ih ih' => exact congrArg₂ LatticeExpression.inf ih ih'

end Maps

section Expansion
-- Project 11 · P.M36813 · lines 43–87
variable {ι : Type} {dep : ι → ℕ} (s : LocalParameters) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem map_zero (a : RankConstraint dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : RankConstraint dep V') := by
  unfold RankConstraint.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem map_box :
    (box dep s (V := V)).map (RankConstraint.map f) = box dep s (V := V') := by
  have pair_map : ∀ b, (slotPair dep s b : LatticeExpression (RankConstraint dep V)).map (RankConstraint.map f) =
      slotPair dep s b := fun b =>
    congrArg₂ LatticeExpression.inf (congrArg LatticeExpression.atom (map_zero f hf _ rfl))
      (congrArg LatticeExpression.atom (map_zero f hf _ rfl))
  unfold box
  generalize (Finset.univ : Finset (WittCoordIdx dep)).toList = L
  cases L with
  | nil => exact congrArg LatticeExpression.atom (map_zero f hf _ rfl)
  | cons b l =>
    rw [map_meet, pair_map, List.map_map,
      show LatticeExpression.map (RankConstraint.map f) ∘ slotPair dep s = slotPair dep s from funext pair_map]

private theorem map_margin :
    (margin dep s (V := V)).map (RankConstraint.map f) = margin dep s (V := V') := by
  unfold margin
  rw [map_inf, map_box s f hf, map_join, List.map_map, map_atom,
    map_zero f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg LatticeExpression.atom (map_zero f hf _ rfl)

private theorem map_expand {W : Type} (g : W → V) (a : Constraint ι W) :
    (expand dep s (mapPoint g a)).map (RankConstraint.map f) = expand dep s (mapPoint (f ∘ g) a) := by
  cases a with
  | atPoint z U θ =>
    simp only [mapPoint, expand]
    rw [map_sup, map_inf, map_box s f hf, map_margin s f hf, map_atom]
    rfl
  | weightCut ω γ =>
    simp only [mapPoint, expand]
    rw [map_sup, map_inf, map_box s f hf, map_margin s f hf, map_atom,
      map_zero f hf _ rfl]
    rfl

end Expansion

-- Project 11 · P.M38138 · lines 85–88, before lattice evaluation.
def localTest {ι V : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : LocalParameters)
    (p n : ℕ) (y : V → ι → ℤ) (x : LatticeExpression (Constraint ι V)) :
    LatticeExpression (RankConstraint dep (ι → ZMod (p ^ n))) :=
  x.bind fun a => expand dep s (mapPoint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)

def reduceTest (T : RuleSystem) (p : ℕ) (y' : T.V → T.ι → ℤ)
    (x : LatticeExpression (RankAtom T)) :
    LatticeExpression (RankConstraint T.dep (T.ι → ZMod (p ^ T.n))) :=
  x.map (RankConstraint.map fun v : Tagged T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))

-- Project 11 · P.M36813 · lines 91–105, equality of expressions.
theorem reduce_up (T : RuleSystem) (s : LocalParameters) (p : ℕ) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool)
    (x : LatticeExpression (Constraint T.ι T.V)) :
    localTest T.dep s p T.n y' x = reduceTest T p y' (up T s b x) := by
  unfold localTest reduceTest up
  rw [map_bind]
  refine congrArg (fun F => LatticeExpression.bind F x) (funext fun a => ?_)
  exact (map_expand s (fun v : Tagged T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : Tagged T)) a).symm

-- Project 11 · P.M36813 · lines 107–116
theorem origin_zero (T : RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.WellFormed) (hV :
        AdmissibleData T Q J q y e)
    (hy' : ∀ v, CompatibleRepresentative q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

end Selection

end RationalAbcReading.Preliminary
