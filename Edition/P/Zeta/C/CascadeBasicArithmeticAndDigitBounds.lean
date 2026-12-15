/- Reading edition
Proves basic modulus factorizations for cascade levels, remainder and carry-free division
identities for signed base digits, uniform magnitude bounds on recursive carries, residue
reduction of coupled variables, and determination of quotient variables by inputs.
-/

module

public import P.Zeta.M.ModularCascadeDefinitionsAndInstances

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.DigitParameters

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable (S : ScaleConditions)

theorem base_pos : 0 < S.P := by
  have := S.hTwoLeP
  omega

theorem N_eq_P_mul_quot (j : ℕ) : S.N j = S.P * S.carryModulus j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.hOneLeR4; omega⟩
  simp only [ScaleConditions.N, ScaleConditions.carryModulus, ScaleConditions.Ω, hr, Nat.add_sub_cancel]
  ring

theorem matrix_agree (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [ScaleConditions.N, h]
  ring

theorem level_zero_eq : S.N 0 = S.Ω * S.totalVGram := by
  simp [ScaleConditions.N, ScaleConditions.totalVGram]

theorem digit_emod_eq (j : ℕ) (a T : ℤ) : digitValue S.P j a T % S.P = T % S.P := by
  unfold digitValue
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem mul_add_ediv_eq_of_lt {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem add_signed_digit_ediv (j : ℕ) (a T : ℤ) : (a + alternatingSign j * digitValue S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast base_pos S
  have ha := Int.emod_def a S.P
  unfold digitValue alternatingSign
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, mul_add_ediv_eq_of_lt hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, mul_add_ediv_eq_of_lt hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem abs_digit_lt_P (j : ℕ) (a T : ℤ) : |digitValue S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast base_pos S
  unfold digitValue
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem abs_T_le_Omega (j : ℕ) (ω : SampleDomain) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast base_pos S
  have hOneLeOmega : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [Construction3.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.baseCoord7 ω c)).le
  | succ j ih =>
    simp only [Construction3.T]
    set t := digitValue S.P j (L.baseVal3 j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, digit_emod_eq, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := abs_digit_lt_P S j (L.baseVal3 j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem castMod_XPrime_eq_delta (j : ℕ) (ω : SampleDomain) : castMod S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.carryModulus j, N_eq_P_mul_quot S j⟩
  funext c
  simp only [castMod, Construction3.X', Construction3.δ, Construction3.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem H_determinedBy_V_A : determinedBy (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [Construction3.H, Construction3.baseVal3, hV, hA]

end ZetaTheory.Local2.ModularCascade.DigitParameters
