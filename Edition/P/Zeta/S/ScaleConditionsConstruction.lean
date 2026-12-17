/- Reading edition
Provides elementary logarithmic and integer rounding bounds and constructs a ladder of
admissible scale conditions above a given modulus with controlled growth and top-modulus
bounds.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.M.ModularCascadeMainProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ScaleLadderBuilder
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_le_exp_of_log_le {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem nat_round_up_mul_bounds (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem exists_mul_pow_between (u Ω P : ℕ) (hP : 1 < P) (hPos22 : 1 ≤ Ω) (hOmegaLeU : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) hPos22)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact hOmegaLeU.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have hPrevPowerTooSmall : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp hPrevPowerTooSmall).le

set_option maxHeartbeats 800000 in
theorem exists_scale_conditions : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      IsAdmissibleExtension E.w E.sc m q → E.AdmissibleModulus m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : ScaleConditions, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        IsAdmissibleExtension E.w E.sc m (S.N 0) ∧ IsAdmissibleExtension E.w E.sc m S.Ω ∧ (∀ j ≤ r, IsAdmissibleExtension E.w E.sc m' (S.N j)) ∧
        IsAdmissibleExtension E.w E.sc m' S.sizeBound3 ∧ (∀ j ≤ r, E.AdmissibleModulus m r (S.N j)) ∧ E.AdmissibleModulus m r S.Ω ∧ E.Υ * S.sizeBound3 ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.sizeBound3 ∧ E.Υ * S.Ω ≤ S.sizeBound3 ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr hRLeMPrime hMPrimeLeZ hmn hAdmissible hqCondition hqX
  obtain ⟨hS1, hS2, -⟩ := hqCondition
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hPPos : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have hFiveLePCast : (5 : ℝ) ≤ E.P := by exact_mod_cast hFiveLeP
  have hOneLtPCast : (1 : ℝ) < E.P := by linarith
  have hPCastPos : (0 : ℝ) < E.P := by linarith
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZNonneg : (0 : ℝ) ≤ E.Z := by linarith
  have hTwiceZLeSq : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have hUpsilonPos : 0 < E.Υ := pow_pos hPPos _
  have hOneLeUpsilon : 1 ≤ E.Υ := hUpsilonPos
  have hUpsilonCastEq : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ]
  have hOneLeUpsilonReal : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeUpsilon
  have hOneLePPowR : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ hPPos
  have hPPowRLeQ : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hUpsilonPos)) hS2
  have hOneLeQ : 1 ≤ q := hOneLePPowR.trans hPPowRLeQ
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with hKEq
  have hZSqLeK : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hSqrtZLeZ : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq hZNonneg
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr hZSqLeK
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have hQCastLeExpZSq : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) hOneLeUpsilonReal).trans hqX
  have hQLePPowK : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := hQCastLeExpZSq.trans hB
    exact_mod_cast h
  have hAbsYPowLeExpZSq : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_of_log_le E.degreeBound11) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul hMPrimeLeZ hSqrtZLeZ hs0 hZNonneg)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := abs_le_exp_of_log_le E.hLoPrimeBound
  have hUpsilonExpLeKAddOne : E.υ ≤ K + 1 := by
    have hLoSqLeExpZSq : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.hLoUpper
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact hLoSqLeExpZSq.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ hOneLtPCast).mp h1
  have hrLeK : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast hRLeMPrime
      linarith
    exact_mod_cast h
  have hAbsLoLeUpsilon : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [hUpsilonCastEq]; exact E.hLoLower
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have hwPos : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨hQLeOmega, hOmegaUpper⟩ := nat_round_up_mul_bounds q (E.P ^ r) (by omega)
  rw [← hw] at hQLeOmega hOmegaUpper
  obtain ⟨Ω, hPos22⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← hPos22] at hQLeOmega hOmegaUpper
  have hOmegaLeTwoQ : Ω ≤ 2 * q := by omega
  have hOneLeOmega : 1 ≤ Ω := hOneLeQ.trans hQLeOmega
  have hOmegaLePow : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := hOmegaLeTwoQ
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) hQLePPowK
      _ = E.P ^ (K + 1) := by ring
  have hUpsilonLePow : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right hPPos hUpsilonExpLeKAddOne
  obtain ⟨sizeBound3, hCeilMaxEq⟩ : ∃ sizeBound3 : ℕ,
      sizeBound3 = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have hProductLeCeil : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ sizeBound3 :=
    hCeilMaxEq ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have hUpsilonOmegaLeCeilCast : (E.Υ : ℝ) * Ω ≤ sizeBound3 := hCeilMaxEq ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have hUpsilonOmegaLeCeil : E.Υ * Ω ≤ sizeBound3 := by exact_mod_cast hUpsilonOmegaLeCeilCast
  have hOneLeCeilMax : 1 ≤ sizeBound3 := le_trans (Nat.mul_le_mul hOneLeUpsilon hOneLeOmega) hUpsilonOmegaLeCeil
  have hCeilLePow : sizeBound3 ≤ E.P ^ (4 * K + 2) := by
    rw [hCeilMaxEq, Nat.ceil_le]
    have hPowRLePowK : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ hOneLtPCast.le hrLeK
    have hUpsilonCastLePow : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast hUpsilonLePow
    have hOmegaCastLePow : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast hOmegaLePow
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact hAbsYPowLeExpZSq.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ hOneLtPCast.le (by omega)
  obtain ⟨a, hALower, hAUpper⟩ := exists_mul_pow_between (E.Υ * sizeBound3) Ω E.P hP1 hOneLeOmega
    ((le_mul_of_one_le_left (Nat.zero_le _) hOneLeUpsilon).trans (hUpsilonOmegaLeCeil.trans (le_mul_of_one_le_left (Nat.zero_le _) hOneLeUpsilon)))
  let S : ScaleConditions := ⟨E.P, w, E.υ, a, r, sizeBound3, by omega, hwPos, hr, hOneLeCeilMax⟩
  have hSOmegaEq : S.Ω = Ω := by rw [hPos22]; rfl
  have hNFormula : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← hSOmegaEq]; rfl
  have hCeilEq2 : S.sizeBound3 = sizeBound3 := rfl
  have hKPolyLeCeilZFifth : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have hZSqLeSqSq : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hHundredLeZ (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hNZeroMulUpsilonLeTop : S.N 0 * E.Υ ≤ E.top := by
    have hRProductLeKProduct : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul hrLeK (by omega)
    rw [hNFormula]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * sizeBound3) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hAUpper (Nat.pow_le_pow_right hPPos hRProductLeKProduct)) hUpsilonLePow
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right hPPos hKPolyLeCeilZFifth
  have hNLeNZero : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [hNFormula, hNFormula]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hPPos
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have hFinalLeN : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [hNFormula, hNFormula]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hPPos
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have hOmegaLeN : ∀ j, Ω ≤ S.N j := fun j => by
    rw [hNFormula]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hPPos)
  have hInitialLeTop : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) hOneLeUpsilon).trans hNZeroMulUpsilonLeTop
  have hUpsilonMulCeilMaxLeNr : E.Υ * sizeBound3 ≤ S.N r := by
    rw [hNFormula, Nat.sub_self, zero_mul, add_zero]; exact hALower
  have hCardMulLogNLeT : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 hNLeTop
    have hOneLeNCast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNCastLePow : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := hNLeTop
      exact_mod_cast this
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hCardLogPLe : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hPCastPos _) E.pow_le
    have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hCardMulLogPNonneg : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg hCardNonneg (Real.log_nonneg hOneLtPCast.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hNCastLePow) hCardNonneg
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (hCardLogPLe.trans hLogZLe) hCardMulLogPNonneg (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg hZNonneg (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right hZNonneg hu]
      _ ≤ E.sc.T := hE.2.1
  have hCeilLeTop : sizeBound3 ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) hOneLeUpsilon).trans (hUpsilonMulCeilMaxLeNr.trans ((hFinalLeN 0).trans hInitialLeTop))
  have hYPowMulLoLeSizeBound : E.sc.Y ^ m' * E.sc.lo ≤ sizeBound3 := by
    have hAbsYPowNonneg : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have hOneLePPowRMulUpsilon : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLtPCast.le) hOneLeUpsilonReal
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left hAbsLoLeUpsilon hAbsYPowNonneg
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg hAbsYPowNonneg (by positivity)) hOneLePPowRMulUpsilon
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ sizeBound3 := hProductLeCeil
  have hRangeEstimate : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.AdmissibleModulus m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans hNZeroMulUpsilonLeTop)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNZeroMulUpsilonLeTop, ?_⟩
  · rw [hSOmegaEq]; exact hQLeOmega
  · rw [hSOmegaEq]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast hOmegaUpper
    push_cast at this
    linarith
  · exact And.intro (hAdmissible.1.trans (by exact_mod_cast hQLeOmega.trans (hOmegaLeN 0)))
      (hCardMulLogNLeT _ (hOneLeQ.trans (hQLeOmega.trans (hOmegaLeN 0))) hInitialLeTop)
  · rw [hSOmegaEq]
    exact And.intro (hAdmissible.1.trans (by exact_mod_cast hQLeOmega))
      (hCardMulLogNLeT _ hOneLeOmega ((hOmegaLeN 0).trans hInitialLeTop))
  · intro j _
    have hCeilLeN : sizeBound3 ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) hOneLeUpsilon).trans (hUpsilonMulCeilMaxLeNr.trans (hFinalLeN j))
    exact And.intro (hYPowMulLoLeSizeBound.trans (by exact_mod_cast hCeilLeN))
      (hCardMulLogNLeT _ (hOneLeOmega.trans (hOmegaLeN j)) ((hNLeNZero j).trans hInitialLeTop))
  · rw [hCeilEq2]
    exact And.intro hYPowMulLoLeSizeBound (hCardMulLogNLeT _ hOneLeCeilMax hCeilLeTop)
  · intro j _
    exact hRangeEstimate _ (hQLeOmega.trans (hOmegaLeN j)) (hNLeNZero j)
  · rw [hSOmegaEq]
    exact hRangeEstimate _ hQLeOmega (hOmegaLeN 0)
  · rw [hCeilEq2]; exact hUpsilonMulCeilMaxLeNr
  · rw [hCeilEq2]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (sizeBound3 : ℝ) := hProductLeCeil
  · rw [hCeilEq2, hSOmegaEq]; exact hUpsilonOmegaLeCeil
  · rw [hSOmegaEq]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast hOmegaLeTwoQ
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end ZetaTheory.ZeroDensityData2.ScaleLadderBuilder

end
