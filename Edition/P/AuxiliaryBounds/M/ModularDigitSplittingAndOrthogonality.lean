/- Reading edition
Splits residues modulo Ωv into independent remainder and quotient coordinates under
nondegeneracy and proves Gram orthogonality between a cone and an independent partition
element.
-/

module
public import P.AuxiliaryBounds.V.VanishingWeightsGramEstimates
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability

def remainderQuotientEquiv (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have hOmegaPos : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ hOmegaPos, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem nondegenerate_indep_remainder_quotient {X : SampleDomain → ZMod (Ω * v)} (hX : Uniform2 X) :
    Uniform2 (fun ω => (remainderQuotientEquiv Ω v (X ω)).1) ∧ Uniform2 (fun ω => (remainderQuotientEquiv Ω v (X ω)).2) ∧
      Indep (fun ω => (remainderQuotientEquiv Ω v (X ω)).1) (fun ω => (remainderQuotientEquiv Ω v (X ω)).2) :=
  nondegenerate_pair_iff.mp (nondegenerate_comp_equiv hX (remainderQuotientEquiv Ω v))

variable (w : Setup2)

theorem Setup2.gram_partition_cone_eq_zero (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type} {Z : SampleDomain → Γ} (hIndepPairZ : Indep E Z) :
    pairing2 (partitionValue (w.A.res P) Z) (w.cone2 P n a E) = 0 := by
  unfold Setup2.cone2
  split_ifs with h
  · rw [← (w.core P).pushforward_partition_element hIndepPairZ.2.1, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1, inner_comm]
    have hConeSpec := ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h) ha
    exact gram_eq_zero_of_indep hIndepPairZ (hConeSpec.outputNode E hE) (hConeSpec.eqv.perm_apply_eq_of_fixes_torsion hE) (partitionElement_fixedByStabilizer hIndepPairZ.2.1)
  · simp

end ZeroEstimates
