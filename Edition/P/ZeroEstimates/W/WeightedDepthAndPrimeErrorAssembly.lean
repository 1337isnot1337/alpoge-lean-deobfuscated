/- Reading edition
Combines weighted depth estimates, logarithmic bounds, and prime sum error terms to bound
the target quantity by four times the logarithmic scale plus an explicit remainder.
-/

module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates.DepthProfileBounds2

theorem prime_sum_le_log_scale_add_error {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes}
    {r n E : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {integerShift a m ℓ β T η K z logScale2 weightBound DerivationBasis X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (hEllLeM : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ integerShift) (ha : 0 < a) (hβ : 0 < β) (hBetaLeA4 : β ≤ a)
    (hmLeT : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ))
    (hη : 0 ≤ η) (hEtaMLe : η * m ≤ 1) (hK : 0 ≤ K) (hKEtaLeTwoEll : K * η ≤ 2 * ℓ) (hzLeMEllPow : z ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : weightBound ≤ 4 * ((∑ α, r α) * integerShift * a) * (logScale2 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)))
    (hDLe16 : DerivationBasis ≤ k * a * ℓ ^ c)
    (hMainIneq4 : (∑ α, r α) * integerShift * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      weightBound + DerivationBasis + (k : ℝ) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
          (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z +
            2 * m * a / ((Q : ℕ) : ℝ) / T) +
        (k : ℝ) * β)
    (hX : X ≤ ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 48 * c * ℓ / m) :
    X ≤ 4 * logScale2 + (5000 + 100 * c) * ℓ ^ (2 * c + 4) / m := by
  have hm : 2 ≤ m := hℓ.trans hEllLeM
  have hm0 : 0 < m := by linarith only [hm]
  have hTPos : 0 < T := by linarith only [hm, hmLeT]
  have hEllPos : 0 < ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have hLogQNonneg2 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hEllPowSplit : ℓ ^ (c + 2) = ℓ ^ c * ℓ ^ 2 := pow_add _ _ _
  have hpow2 : ℓ ^ (2 * c + 4) = (ℓ ^ c * ℓ ^ 2) ^ 2 := by
    rw [show 2 * c + 4 = (c + 2) + (c + 2) by ring, pow_add, hEllPowSplit]; ring
  rw [hEllPowSplit] at hDA
  rw [hpow2]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ (by linarith only [hℓ]) (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have hSumRPos : 0 < ∑ α, r α := by linarith only [hsr, hkPos]
  have hKappaPos : 0 < integerShift := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  set A := (∑ α, r α) * integerShift * a with hA
  have hAPos : 0 < A := mul_pos (mul_pos hSumRPos hKappaPos) ha
  have hka : (k : ℝ) * a ≤ 2 * u * A / m := by
    rw [le_div_iff₀ hm0]
    have h1 : m ≤ u * integerShift := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 hkPos.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * ∑ α, r α)
      (mul_pos hu0 hKappaPos).le
    have hExpEqPow2 : (k : ℝ) * m ≤ 2 * (∑ α, r α) * (u * integerShift) := by linarith only [e1, e2]
    have hMulALe := mul_le_mul_of_nonneg_right hExpEqPow2 ha.le
    rw [hA]; linarith only [hMulALe]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hn0, hn1⟩ := hn α
    obtain ⟨hENonneg, hEBound⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, hrUpper⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 hEBound hENonneg (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have hDivQLe : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le hTPos.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrUpper ha.le) hTPos.le
      linarith only [h, e, e2]
    have hProdLe16 : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have hFourEtaNonneg : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg hFourEtaNonneg (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hFourEtaNonneg) hKEtaLeTwoEll (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos hEllPos ha; linarith only [this]) hq.le) hEtaMLe
      linarith only [h1, e, h2]
    have hExpEqPow2 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [hDivQLe, t2, hProdLe16, hExpEqPow2]
  have hLogWeightedSum : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hLogQNonneg2 Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ)) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have hKaNonneg : 0 ≤ (k : ℝ) * a := (mul_pos hkPos ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg hKaNonneg (by linarith only [hc0, hEllPos, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [hKaNonneg]) hTPos.le))
      _ = _ := by field_simp; ring
  have hsq : Real.sqrt z ≤ m * ℓ := by
    have h : z ≤ (m * ℓ) ^ 2 := by
      have e : 0 ≤ m * ℓ ^ 2 * (m - 1) :=
        mul_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ)) (by linarith only [hm])
      nlinarith only [hzLeMEllPow, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ := Real.sqrt_sq (mul_pos hm0 hEllPos).le
  have hLogWeightedErrorBound : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
      2 * β + (600 * ℓ + 2) * a * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
        β / T * Real.log ((Q : ℕ) : ℝ) + (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hq := hQ Q
      have hq' := hq.ne'
      have hm' := hm0.ne'
      have t1 : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤ 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) ≤ 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
          mul_nonneg (by positivity) (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
        have h := mul_le_mul_of_nonneg_left hsq h0
        have e : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * (m * ℓ) = 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
          field_simp; ring
        linarith only [h, e]
      have t2 : 2 * m * a / ((Q : ℕ) : ℝ) / T ≤ 2 * a / ((Q : ℕ) : ℝ) := by
        have e : 2 * m * a / ((Q : ℕ) : ℝ) / T = 2 * a / ((Q : ℕ) : ℝ) * (m / T) := by
          field_simp
        rw [e]
        exact mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) (div_le_one_of_le₀ hmLeT hTPos.le)
      refine le_trans (mul_le_mul_of_nonneg_left (c := β / T + 600 * ℓ * a / ((Q : ℕ) : ℝ) +
        2 * a / ((Q : ℕ) : ℝ)) ?_ (hLogQNonneg2 Q)) (le_of_eq ?_)
      · linarith only [t1, t2]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (β / T * Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = β / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ β / T * (2 * T) + (600 * ℓ + 2) * a * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0 (div_nonneg hβ.le hTPos.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (by linarith only [hEllPos]) ha.le))
      _ = _ := by field_simp
  have hKMulLe := mul_le_mul_of_nonneg_left hLogWeightedErrorBound hkPos.le
  have hKBetaLe : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left hBetaLeA4 hkPos.le
  set logWeightedSum := ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q with hKS
  have hAProductBound : A * logWeightedSum ≤ 4 * A * (logScale2 + 3 / m) + k * a * ((8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      4 * (u * ℓ ^ 2) + u + 2 + (600 * ℓ + 2) * (2 * ℓ + 2) + 1) := by
    linarith only [hMainIneq4, hLogWeightedSum, hDA, hDLe16, hKMulLe, hKBetaLe]
  have f1 : 2 * ℓ ^ 2 ≤ u * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hu2, hℓ]) (sq_nonneg ℓ)
  have hTwiceEllLeSq : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith only [hℓ]
  have f2 : 4 * ℓ ≤ u * ℓ ^ 2 := by linarith only [f1, hTwiceEllLeSq]
  have hEightLeUEllSq : 8 ≤ u * ℓ ^ 2 := by linarith only [f2, hℓ]
  have hUFourLeUEllSq : u * 4 ≤ u * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ]) hu0.le
  have hTwiceUEllLeUEllMulEll : u * ℓ * 2 ≤ u * ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ (mul_pos hu0 hEllPos).le
  have hCFourEllLeCUEllSq : (c : ℝ) * (4 * ℓ) ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left f2 hc0
  have hCEightLeCUEllSq : (c : ℝ) * 8 ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left hEightLeUEllSq hc0
  have hErrorSumBound : (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 + 4 * (u * ℓ ^ 2) + u + 2 +
      (600 * ℓ + 2) * (2 * ℓ + 2) + 1 ≤ (1011 + 6 * c) * (u * ℓ ^ 2) := by
    linarith only [f1, f2, hEightLeUEllSq, hUFourLeUEllSq, hTwiceUEllLeUEllMulEll, hCFourEllLeCUEllSq, hCEightLeCUEllSq]
  have hKaNonneg : 0 ≤ (k : ℝ) * a := (mul_pos hkPos ha).le
  have hB0 : 0 ≤ (1011 + 6 * (c : ℝ)) * (u * ℓ ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hErrorSumBound hKaNonneg
  have h2 := mul_le_mul_of_nonneg_right hka hB0
  have hfin : A * logWeightedSum ≤ A * (4 * logScale2 + 12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by
    have e : 2 * u * A / m * ((1011 + 6 * c) * (u * ℓ ^ 2)) =
        A * (2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by ring
    have e2 : 4 * A * (logScale2 + 3 / m) = A * (4 * logScale2 + 12 / m) := by ring
    linarith only [hAProductBound, h1, h2, e, e2]
  have hCancelledBound := le_of_mul_le_mul_left hfin hAPos
  have g1 : 4 * (u * (u * ℓ ^ 2)) ≤ (u * ℓ ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by nlinarith only [hℓ] : (4 : ℝ) ≤ ℓ ^ 2)
      (mul_pos hu0 (mul_pos hu0 (by positivity : (0 : ℝ) < ℓ ^ 2))).le
    have e : ℓ ^ 2 * (u * (u * ℓ ^ 2)) = (u * ℓ ^ 2) ^ 2 := by ring
    linarith only [h, e]
  have g2 := mul_le_mul_of_nonneg_left g1 hc0
  have hTwelveLeUEllSqSq : 12 ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [hEightLeUEllSq]
  have hEllLeUEllSqSq : ℓ ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [f2, hEightLeUEllSq, hℓ]
  have hCMulBound := mul_le_mul_of_nonneg_left hEllLeUEllSqSq hc0
  have hCUEllSqSqNonneg : 0 ≤ (c : ℝ) * (u * ℓ ^ 2) ^ 2 := by positivity
  have hnum : 12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ ≤
      (5000 + 100 * c) * (u * ℓ ^ 2) ^ 2 := by
    linarith only [g1, g2, hTwelveLeUEllSqSq, hCMulBound, hCUEllSqSqNonneg]
  have hNumDivMLe := div_le_div_of_nonneg_right hnum hm0.le
  have e : (12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ) / m =
      12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m + 48 * c * ℓ / m := by ring
  linarith only [hX, hCancelledBound, hY, hNumDivMLe, e]


theorem weighted_depth_log_sum_le {k c : ℕ} {r nn : Fin k → ℝ} {a integerShift ℓ lq logScale2 m nb : ℝ} (ha : 0 ≤ a)
    (hr : ∀ α, 0 ≤ r α ∧ r α ≤ 2) (hℓ : 2 ≤ ℓ) (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ logScale2 + 3 / m) (hFactorLe4 : lq ≤ 2 * ℓ)
    (hnb : nb * lq ≤ ℓ ^ (c + 2)) (hn : ∑ α, r α * nn α ≤ (4 * ∑ α, r α) * integerShift + k * ℓ ^ c) (hκ : 0 ≤ integerShift) :
    ∑ α, r α * a * ((nn α + nb) * lq) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * integerShift * a) * (logScale2 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
  have e : ∑ α, r α * a * ((nn α + nb) * lq) = a * lq * ∑ α, r α * nn α + a * (nb * lq) * ∑ α, r α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hSumRNonneg : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr α).1
  have hSumRLe : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hOneLeEll : 1 ≤ ℓ := by linarith only [hℓ]
  have hp1 : 2 * (ℓ ^ c * ℓ) ≤ ℓ ^ (c + 2) := by
    rw [pow_add, sq]
    have := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ] : 2 * ℓ ≤ ℓ * ℓ) (by positivity : (0 : ℝ) ≤ ℓ ^ c)
    linarith only [this]
  have hp2 : ℓ ^ c ≤ ℓ ^ (c + 2) := pow_le_pow_right₀ hOneLeEll (by omega)
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hALogQNonneg : 0 ≤ a * lq := mul_nonneg ha hLqNonneg
  have t1 := mul_le_mul_of_nonneg_left hn hALogQNonneg
  have t2 : a * lq * (k * ℓ ^ c) ≤ k * a * ℓ ^ (c + 2) := by
    have := mul_le_mul_of_nonneg_left hFactorLe4 (by positivity : (0 : ℝ) ≤ k * a * ℓ ^ c)
    have h2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ k * a)
    nlinarith only [this, h2]
  have hProdLe16 : a * (nb * lq) * ∑ α, r α ≤ k * a * (2 * ℓ ^ (c + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hnb ha
    have h2 := mul_le_mul h1 hSumRLe hSumRNonneg (by positivity)
    nlinarith only [h2]
  have hALogQSumBound : a * lq * ((4 * ∑ α, r α) * integerShift) ≤ 4 * ((∑ α, r α) * integerShift * a) * (logScale2 + 3 / m) := by
    have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 4 * ((∑ α, r α) * integerShift * a))
    nlinarith only [this]
  have hKAMulLe := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ k * a)
  rw [e]
  nlinarith only [t1, t2, hProdLe16, hALogQSumBound, hKAMulLe]

end ZeroEstimates.DepthProfileBounds2
