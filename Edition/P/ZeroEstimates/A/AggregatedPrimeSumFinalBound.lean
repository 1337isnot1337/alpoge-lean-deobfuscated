/- Reading edition
Combines interval, profile, scale and error hypotheses over k components to bound a
weighted prime sum by an explicit polynomial expression in the level parameters divided by
m.
-/

module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates.Field.Quantitative2.ErrorAggregation

theorem prime_sum_le_aggregate_error {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {kappa a m ℓ β T η K z lq d ce supportedSet mainTerm errorTerm17 lambdaNNReal X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (hEllLeM : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ kappa) (ha : 0 < a) (hβ : 0 < β) (hBetaLeA2 : β ≤ a)
    (hmLeT : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * kappa + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (hWeightBounds : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (hEtaMLeOne : η * m ≤ 1) (hK : 0 ≤ K) (hKEtaLeTwoEll : K * η ≤ 2 * ℓ) (hzNonneg : 0 ≤ z) (hzLeMEllPow : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (hConstantNonneg2 : 0 ≤ supportedSet) (hExpNonneg3 : supportedSet ≤ ℓ)
    (hLambdaNonneg6 : 0 ≤ lambdaNNReal) (hLambdaLeMEllSq : lambdaNNReal ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : mainTerm ≤ ∑ α, r α * a * (lambdaNNReal + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (hErrorLeKAEllPow : errorTerm17 ≤ k * a * ℓ ^ c)
    (hWeightedSumBound2 : (∑ α, r α) * kappa * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      mainTerm + errorTerm17 - (1 - η) * lambdaNNReal * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lambdaNNReal + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans hEllLeM
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have hTPos : 0 < T := by linarith only [hm, hmLeT]
  have hT' : T ≠ 0 := hTPos.ne'
  have hEllPos : 0 < ℓ := by linarith only [hℓ]
  have hNonnegEll : 0 ≤ ℓ := hEllPos.le
  have hOneLeEll : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have hLogQNonneg2 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (hWeightBounds Q).1 (hLogQNonneg2 Q)
  have hPowSplit : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [hPowSplit]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ hOneLeEll (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have hSumRLe : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hSumHiNonneg : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have hSumHiLe : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumExpand : ∑ α, r α * a * (lambdaNNReal + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * lambdaNNReal * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hSumSub : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set boundedWeightRepresentation := ∑ α, r α with hSAux4
  set sumRN := ∑ α, r α * n α with hSumRNDef
  set sumHi := ∑ α, hi α with hSumHiDef
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with hSfDef
  have hFactorPos : 0 < boundedWeightRepresentation := by linarith only [hsr, hkPos]
  have hKappaPos : 0 < kappa := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have hProdPos : 0 < boundedWeightRepresentation * kappa * a := mul_pos (mul_pos hFactorPos hKappaPos) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (boundedWeightRepresentation * kappa * a) := by
    have h1 : m ≤ u * kappa := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 hkPos.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * boundedWeightRepresentation)
      (mul_pos hu0 hKappaPos).le
    have hExpEqPow2 : (k : ℝ) * m ≤ 2 * boundedWeightRepresentation * (u * kappa) := by linarith only [e1, e2]
    have hMulA := mul_le_mul_of_nonneg_right hExpEqPow2 ha.le
    linarith only [hMulA]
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
    have hPrimeTermBound : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have hFourEtaNonneg : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg hFourEtaNonneg (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hFourEtaNonneg) hKEtaLeTwoEll (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos hEllPos ha; linarith only [this]) hq.le) hEtaMLeOne
      linarith only [h1, e, h2]
    have hExpEqPow2 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [hDivQLe, t2, hPrimeTermBound, hExpEqPow2]
  have hSumBound : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have hNeZero26 : 0 ≤ (k : ℝ) * a := (mul_pos hkPos ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg hNeZero26 (by linarith only [hc0, hEllPos, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [hNeZero26]) hTPos.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg hNonnegEll 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [hzLeMEllPow, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos hEllPos 2)).le
  have hSqLe : supportedSet ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hConstantNonneg2 hExpNonneg3 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) hNonnegEll
    have h2 := pow_nonneg hNonnegEll 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hHiNonneg2, hHiLe⟩ := hhi α
    have hTermNonneg : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * supportedSet ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hSqLe]) hTermNonneg) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) hTermNonneg)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * supportedSet ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) hEtaMLeOne
      linarith only [h, e, h2]
    have hPrimeTermBound : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) hNonnegEll
      have h := mul_le_mul_of_nonneg_left hHiLe h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have hExpEqPow2 : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, hPrimeTermBound, hExpEqPow2]
  have hSumBoundAux : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos hkPos hβ; linarith only [this]) hTPos.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos hkPos ha).le hB0))
      _ = _ := by field_simp <;> ring
  have hKBound7 : (k : ℝ) * (10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lambdaNNReal + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have hInvTermNonneg : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * supportedSet ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hSqLe]) hInvTermNonneg) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) hInvTermNonneg)
    have h2 := mul_le_mul h1 hLambdaLeMEllSq hLambdaNonneg6
      (mul_nonneg (mul_nonneg (by positivity) hInvTermNonneg) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lambdaNNReal =
        10 ^ 4 * supportedSet ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * lambdaNNReal := by ring
    have h3 : 10 ^ 4 * supportedSet ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lambdaNNReal + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, hBetaLeA2]
    have := mul_le_mul_of_nonneg_left h3 hkPos.le
    linarith only [this]
  have hMainBound : mainTerm + errorTerm17 - (1 - η) * lambdaNNReal * ∑ α, (r α * a - hi α) ≤
      4 * (boundedWeightRepresentation * kappa * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [hSumSub]
    have hEtaLamLe : η * lambdaNNReal ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hLambdaLeMEllSq hη
      have h2 := mul_le_mul_of_nonneg_right hEtaMLeOne (sq_nonneg ℓ)
      linarith only [h, h2]
    have hAMulLe : a * boundedWeightRepresentation ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left hSumRLe ha.le; linarith only [this]
    have hEtaLamProdLe : η * lambdaNNReal * (a * boundedWeightRepresentation) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul hEtaLamLe hAMulLe (mul_nonneg ha.le hFactorPos.le) (sq_nonneg ℓ)
    have hOneSubEtaLe : (1 - η) * lambdaNNReal * sumHi ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul hLambdaLeMEllSq hSumHiLe hSumHiNonneg (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (lambdaNNReal * sumHi) := mul_nonneg hη (mul_nonneg hLambdaNonneg6 hSumHiNonneg)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg hLqNonneg (by linarith only [hd])
    have hLqDivLe : lq / d ≤ 2 * ℓ := (div_le_self hLqNonneg hd).trans hlq
    have hLqSumLe : a * (lq / d) * sumRN + a * (lq / d) * boundedWeightRepresentation ≤
        4 * (boundedWeightRepresentation * kappa * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : sumRN + boundedWeightRepresentation ≤ 4 * boundedWeightRepresentation * kappa + k * u + 2 * k := by linarith only [hnr, hSumRLe]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right hLqDivLe (mul_nonneg (mul_pos hkPos ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have hCoefLe : a * (2 * ce + 3) * ℓ * boundedWeightRepresentation ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left hSumRLe (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) hNonnegEll)
    linarith only [hDA, hSumExpand, hErrorLeKAEllPow, hEtaLamProdLe, hOneSubEtaLe, hLqSumLe, hCoefLe]
  have hOneLeSum : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨constSq, hConstSqDef⟩ : ∃ constSq : ℝ, constSq = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hConstSqDef]
  have hLeConstSq : (c : ℝ) + ce + 1 ≤ constSq := by rw [hConstSqDef]; nlinarith only [hOneLeSum]
  have hCLeC : (c : ℝ) ≤ constSq := by linarith only [hLeConstSq, hce]
  have hCeLeC : ce ≤ constSq := by linarith only [hLeConstSq, hc0]
  have hOneLeC : (1 : ℝ) ≤ constSq := by linarith only [hLeConstSq, hc0, hce]
  have hCCeLeC : (c : ℝ) * ce ≤ constSq := by
    rw [hConstSqDef, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [hOneLeSum])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ hOneLeEll (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ hOneLeEll (by norm_num)
  have hPow4Le6 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ hOneLeEll (by norm_num)
  have hPow5Le6 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ hOneLeEll (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hOneLeEll
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ constSq → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ constSq * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [hOneLeC])) hW hw'
        (mul_nonneg (by linarith only [hOneLeC]) hu0.le)⟩
  have hEllSqNonneg := pow_nonneg hNonnegEll 2
  obtain ⟨hWittFamily, hKeyBound⟩ := key 1 1 1 zero_le_one hOneLeC zero_le_one hu1 zero_le_one p0
  obtain ⟨hCLower2, hCUpper⟩ := key c 1 1 hc0 hCLeC zero_le_one hu1 zero_le_one p0
  obtain ⟨hCeEllLower, hCeEllUpper⟩ := key ce 1 ℓ hce hCeLeC zero_le_one hu1 hNonnegEll p1
  obtain ⟨hCEllLower, hCEllUpper⟩ := key c 1 ℓ hc0 hCLeC zero_le_one hu1 hNonnegEll p1
  obtain ⟨hEllLower2, hEllUpper⟩ := key 1 1 ℓ zero_le_one hOneLeC zero_le_one hu1 hNonnegEll p1
  obtain ⟨hEllSqLower, hEllSqUpper⟩ := key 1 1 (ℓ ^ 2) zero_le_one hOneLeC zero_le_one hu1 hEllSqNonneg p2
  obtain ⟨hUEllLower, hUEllUpper⟩ := key 1 u ℓ zero_le_one hOneLeC hu0.le le_rfl hNonnegEll p1
  obtain ⟨hULower2, hUUpper⟩ := key 1 u 1 zero_le_one hOneLeC hu0.le le_rfl zero_le_one p0
  obtain ⟨hEll4Lower, hEll4Upper⟩ := key 1 1 (ℓ ^ 4) zero_le_one hOneLeC zero_le_one hu1 (pow_nonneg hNonnegEll 4) hPow4Le6
  obtain ⟨hEll5Lower, hEll5Upper⟩ := key 1 1 (ℓ ^ 5) zero_le_one hOneLeC zero_le_one hu1 (pow_nonneg hNonnegEll 5) hPow5Le6
  obtain ⟨hEll6Lower, hEll6Upper⟩ := key 1 1 (ℓ ^ 6) zero_le_one hOneLeC zero_le_one hu1 (pow_nonneg hNonnegEll 6) le_rfl
  obtain ⟨hCCeEllSqLower, hCCeEllSqUpper⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) hCCeLeC zero_le_one hu1 hEllSqNonneg p2
  obtain ⟨hCCeEllLower, hCCeEllUpper⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) hCCeLeC zero_le_one hu1 hNonnegEll p1
  obtain ⟨hCEllSqLower, hCEllSqUpper⟩ := key c 1 (ℓ ^ 2) hc0 hCLeC zero_le_one hu1 hEllSqNonneg p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [hWittFamily, hCLower2, hCeEllLower, hCEllLower, hEllLower2, hEllSqLower, hUEllLower, hULower2, hEll4Lower, hEll5Lower, hEll6Lower, hCCeEllSqLower, hCCeEllLower, hCEllSqLower]
  have hPBound : P ≤ 2 * 10 ^ 5 * (constSq * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [hWittFamily, hCLower2, hCeEllLower, hCEllLower, hEllLower2, hEllSqLower, hUEllLower, hULower2, hEll4Lower, hEll5Lower, hEll6Lower, hCCeEllSqLower, hCCeEllLower, hCEllSqLower,
      hKeyBound, hCUpper, hCeEllUpper, hCEllUpper, hEllUpper, hEllSqUpper, hUEllUpper, hUUpper, hEll4Upper, hEll5Upper, hEll6Upper, hCCeEllSqUpper, hCCeEllUpper, hCEllSqUpper]
  have hSfBound2 : boundedWeightRepresentation * kappa * a * Sf ≤ 4 * (boundedWeightRepresentation * kappa * a) * (lq / d) + k * a * P := by
    have hKBetaLe : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left hBetaLeA2 hkPos.le
    rw [hP]
    linarith only [hWeightedSumBound2, hSumBound, hSumBoundAux, hKBound7, hMainBound, hKBetaLe]
  have hSfBound : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ boundedWeightRepresentation * kappa * a * (2 * u * P / m) := by
      rw [show boundedWeightRepresentation * kappa * a * (2 * u * P / m) = 2 * u * (boundedWeightRepresentation * kappa * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : boundedWeightRepresentation * kappa * a * Sf ≤ boundedWeightRepresentation * kappa * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [hSfBound2, h1]
    exact le_of_mul_le_mul_left h2 hProdPos
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * constSq * (u ^ 2 * ℓ ^ 8) := by
    have hBaseNonneg : 0 ≤ constSq * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [hOneLeC]) hu0.le) (pow_nonneg hNonnegEll 6)
    have hMulU : constSq * u * ℓ ^ 6 ≤ constSq * u * ℓ ^ 6 * u := le_mul_of_one_le_right hBaseNonneg hu1
    have hMulEllSq : constSq * u * ℓ ^ 6 * u ≤ constSq * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg hBaseNonneg hu0.le) (one_le_pow₀ hOneLeEll)
    have hTwoUP : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (constSq * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left hPBound (by linarith only [hu0])
    linarith only [hTwoUP, hMulU, hMulEllSq, hCEllUpper, hBaseNonneg]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * constSq * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, hSfBound, e1, e2, h3]

end ZeroEstimates.Field.Quantitative2.ErrorAggregation
