/- Reading edition
The valuation is strictly increasing and modular, with limits for monotone
sequences of bounded value. The relative value of a over b is val(a) − val(a ∧
b). In a shifted lattice, translation by s adds s times the rank to the value.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf2 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export ValuedLattice (val)

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def dist2 (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end ValuedLattice

class CompleteValuedLattice (L : Type*) extends CompleteLattice L, ValuedLattice L where
  val_bot : val (⊥ : L) = 0
def mass2 (L : Type*) [CompleteValuedLattice L] : ℝ := val (⊤ : L)

class ShiftValuedLattice (L : Type*) [Lattice L] extends ValuedLattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  volumeShift : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  heightOrigin : val base = 0
  baseLeShift : ∀ s, 0 ≤ s → base ≤ shift s base

end AuxiliaryTheory
