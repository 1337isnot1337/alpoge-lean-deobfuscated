/- Reading edition
Establishes scale and logarithmic bounds for tower assembly parameters and expresses the
final modulus as a power-of-two multiple of each intermediate modulus.
-/

module
public import P.AuxiliaryBounds.T.TowerParametersForSplitPrimes

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.FrobeniusPrimeSumBounds
open ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem tower_assembly_scale_bounds {w : Setup2 L} {c c' growthExponent3 cH m : ℕ} {q₀ : Nat.Primes} (P : TowerAssemblyParams w c c' growthExponent3 cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.targetModulus n ≤ P.commonModulus) ∧ 1 ≤ P.commonModulus ∧
      (Fintype.card w.D : ℝ) * Real.log (P.commonModulus : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.commonModulus ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.supportedSet ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have hTwoLeM : (2 : ℝ) ≤ m := P.hTwoLeEll.trans P.hEllLeM3
  have hm0 : (0 : ℝ) < m := by linarith only [hTwoLeM]
  have hη := P.g.eta_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hOneLeQ : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hellNonneg : (0 : ℝ) ≤ P.ℓ := by linarith [P.hTwoLeEll]
  have hCardDPos : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with hVrPos
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with hDataZ
  have hHundredLeT : 100 ≤ T := P.sc.hundred_le_T
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [hTwoLeM])
  have hqZeroLeZ : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hOneLeZ : 1 ≤ Z := hOneLeQ.trans hqZeroLeZ
  have hFourZPowLeT : (4 * Z) ^ Fintype.card w.D ≤ T := P.hPowCardLe
  have hFourZLeT : 4 * Z ≤ T := (le_self_pow₀ (by linarith) hCardDPos.ne').trans hFourZPowLeT
  have hZT : Z ≤ T := by linarith only [hFourZLeT, hOneLeZ]
  have hLogTLeEll : Real.log T ≤ ℓ := P.hLogTLeL
  have hLogZLeEll : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans hLogTLeEll
  have hVrLeQZero : vr ≤ (q₀ : ℝ) := by
    have h := P.hExpLEtaBound
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, hOneLeQ]
    linarith only [h, this]
  have hLpEtaLeEll : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (hVrLeQZero.trans (hqZeroLeZ.trans hZT))).trans hLogTLeEll
  have hExpKEtaLeVrSq : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [hVrPos, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.K_le_two_L
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have hqZeroSqLeZ : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [hDataZ, sq]; exact this
  have hExpKEtaLeT : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul hVrLeQZero hVrLeQZero (by positivity) (by linarith)
    linarith only [hExpKEtaLeVrSq, this, hqZeroSqLeZ, hZT]
  have hmPowFourLeZ : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hOneLeQ
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, hDataZ]; exact pow_le_pow_left₀ (by positivity) e 2
  have hFourLogMLeEll : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) hmPowFourLeZ).trans hLogZLeEll
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hmLeT : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, hmPowFourLeZ, hZT]
  have hBoundLe4 : ∀ n ≤ 2 * m, P.targetModulus n ≤ P.commonModulus := by
    intro n hn
    rw [P.hLastEq3, P.hModulusProduct, P.hModulusProduct]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.hEMono2 n hn)))
  have hOneLeModulus : 1 ≤ P.commonModulus := by rw [P.hLastEq3]; exact P.hPos28 _
  have hCardLogModulusLeT : (Fintype.card w.D : ℝ) * Real.log (P.commonModulus : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.hLogModulusLeMEllSq (by positivity)).trans P.hCardMLe
  have hNPos14 : 0 < P.N₀ := by rw [P.hNZeroEq]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hNPos14
  have hNZeroLeModulus : P.N₀ ≤ P.commonModulus := by
    have h := P.hPos28 (2 * m)
    rw [P.hLastEq3, P.hModulusProduct]; rw [P.hModulusProduct] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have hLogNZeroLeMEllSq : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast hNZeroLeModulus)).trans P.hLogModulusLeMEllSq
  have hEtaMulLeOne : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.hEtaLeInv hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have hKEtaLeTwoEll : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.K_le_two_L
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, hLpEtaLeEll]
  have hCardMEllSqLeMEllCube : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.reduction8.filtrationScore_le_genericInner.trans P.scale_le_S
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [hOneLeQ]) P.hLogQBound5).trans hLogTLeEll
    linarith only [this, hellNonneg]
  have hScaleNonneg : 0 ≤ w.supportedSet := by have := w.reduction8.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [hFourLogMLeEll, P.hTwoLeEll]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, hellNonneg]
  exact ⟨hOneLeZ, hFourZLeT, hZT, hLogZLeEll, hqZeroLeZ, hVrLeQZero, hLpEtaLeEll, hExpKEtaLeVrSq, hExpKEtaLeT, hFourLogMLeEll, hmLeT, hBoundLe4, hOneLeModulus, hCardLogModulusLeT, hNPos14, hNZeroLeModulus, hLogNZeroLeMEllSq,
    hEtaMulLeOne, hKEtaLeTwoEll, hCardMEllSqLeMEllCube, hlq, hScaleNonneg, hY⟩

theorem tower_modulus_factor_and_log_bounds {w : Setup2 L} {c c' growthExponent3 cH m : ℕ} {q₀ : Nat.Primes} (P : TowerAssemblyParams w c c' growthExponent3 cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.commonModulus = P.targetModulus n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.targetModulus n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (growthExponent3 : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.targetModulus n : ℝ) ∧ Real.log (P.targetModulus n : ℝ) ≤ Real.log (P.commonModulus : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hBoundLe4, -, -, hNPos14, -⟩ := tower_assembly_scale_bounds P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.hPos28 n),
    Real.log_le_log (by exact_mod_cast P.hPos28 n) (by exact_mod_cast hBoundLe4 n hn)⟩⟩
  · rw [P.hLastEq3, P.hModulusProduct, P.hModulusProduct]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.hEMono2 _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hNPos14
    have h := P.hPos28 n
    rw [P.hModulusProduct] at h
    have hmZeroPos : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hvOnePos : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hScaledProductPos : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast hmZeroPos) (by positivity)) (by exact_mod_cast hvOnePos)
    rw [P.hModulusProduct]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) hScaledProductPos.ne']
    have := P.hLogLe26 _ hn
    linarith only [this]

end ZeroEstimates.Field.Quantitative2.FrobeniusPrimeSumBounds
