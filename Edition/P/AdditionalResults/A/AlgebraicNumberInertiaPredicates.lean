/- Reading edition
Defines pointwise stabilizers of algebraic numbers, residue power congruences, inertia
above a prime threshold and subgroups containing the stabilizer of a finite set.
-/

import Mathlib

namespace AbelianVarietyArithmetic

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def Invariant2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev AlgNumbers := AlgebraicClosure ℚ

abbrev ComplexSubfield := IntermediateField ℚ AlgNumbers

noncomputable abbrev absoluteGaloisGroup (k : ComplexSubfield) := Invariant2 (k : Set AlgNumbers)

def ActsByResiduePower {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def InertiaAbove (m : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgNumbers →+* PadicAlgCl p), m < p ∧ ActsByResiduePower e 1 g

def ContainsFiniteStabilizer {k : ComplexSubfield} (N : Subgroup (absoluteGaloisGroup k)) : Prop :=
  ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end AbelianVarietyArithmetic
