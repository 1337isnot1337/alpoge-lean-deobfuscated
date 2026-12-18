/- Reading edition
Collects the main arithmetic, probabilistic, nondegeneracy, and determination theorems for
the modular cascade, covering modulus factorizations, digit bounds, quotient
error probabilities, complementary encodings, and mutual determination of residues and
digits. Warning: matrix_agree states a modulus factorization. No matrix appears in it.
-/

module

public import P.Zeta.M.ModularCascadeDefinitionsAndInstances
public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds
public import P.Zeta.C.CascadeFrameNondegeneracy
public import P.Zeta.C.CascadeQuotientMismatchProbability
public import P.Zeta.C.CascadeQuotientEncodingEquivalence
public import P.Zeta.P.PrefixResidueAndDigitDetermination
public import P.Zeta.P.PrefixResidueJointNondegeneracy

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

namespace ScaleConditions

variable (S : ScaleConditions)

theorem N_eq_P_mul_quot (j : ℕ) : S.N j = S.P * S.carryModulus j :=
  DigitParameters.N_eq_P_mul_quot S j

theorem matrix_agree (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  DigitParameters.matrix_agree S j hj

theorem level_zero_eq : S.N 0 = S.Ω * S.totalVGram :=
  DigitParameters.level_zero_eq S

end ScaleConditions

variable {D : Type} [Fintype D] [DecidableEq D]

namespace Construction3

variable {S : ScaleConditions} (L : Construction3 S D)

theorem digit_emod_eq (j : ℕ) (a T : ℤ) : digitValue S.P j a T % S.P = T % S.P :=
  DigitParameters.digit_emod_eq S j a T

theorem add_signed_digit_ediv (j : ℕ) (a T : ℤ) : (a + alternatingSign j * digitValue S.P j a T) / S.P = a / S.P :=
  DigitParameters.add_signed_digit_ediv S j a T

theorem abs_digit_lt_P (j : ℕ) (a T : ℤ) : |digitValue S.P j a T| < S.P :=
  DigitParameters.abs_digit_lt_P S j a T

theorem abs_T_le_Omega (j : ℕ) (ω : SampleDomain) (c : D) : |L.T j ω c| ≤ S.Ω :=
  DigitParameters.abs_T_le_Omega L j ω c

theorem nondegenerate_prefix_suffix (j : ℕ) (hj : j ≤ S.r) :
    Uniform2 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.nondegenerate_prefix_suffix L j hj

theorem castMod_XPrime_eq_delta (j : ℕ) (ω : SampleDomain) : castMod S.P (L.X' j ω) = L.δ j ω :=
  DigitParameters.castMod_XPrime_eq_delta L j ω

theorem prob_castDiv_XPrime_ne_H_le (j : ℕ) (hj : j < S.r) :
    prob (fun ω => divValMap S.P (S.carryModulus j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.prob_castDiv_XPrime_ne_H_le L j hj

theorem H_determinedBy_V_A : determinedBy (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  DigitParameters.H_determinedBy_V_A L

theorem nondegenerate_H : Uniform2 fun ω (j : Fin S.r) => L.H j ω :=
  QuotientEncoding.nondegenerate_H L

theorem exists_complement_H_V_A : ∃ (m : ℕ) (C : SampleDomain → Fin m),
    Uniform2 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ determinedBy C (fun ω => (L.V ω, L.A ω)) ∧
      determinedBy (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  QuotientEncoding.exists_complement_H_V_A L

theorem prefixMod_determinedBy_delta (j : ℕ) (hj : j < S.r) :
    determinedBy (fun ω => (L.upper_companion (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  WeightedSupportSystem.prefixMod_determinedBy_delta L j hj

theorem delta_determinedBy_prefixMod (j : ℕ) (hj : j < S.r) :
    determinedBy (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.upper_companion (j + 1) ω, L.V ω, L.A ω)) :=
  WeightedSupportSystem.delta_determinedBy_prefixMod L j hj

theorem nondegenerate_prefixMod_V_A : Uniform2 fun ω => (L.upper_companion S.r ω, L.V ω, L.A ω) :=
  ControlData.nondegenerate_prefixMod_V_A L

end Construction3

end ZetaTheory.Local2.ModularCascade
