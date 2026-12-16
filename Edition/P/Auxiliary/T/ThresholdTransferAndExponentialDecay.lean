/- Reading edition
Proves closure and rescaling for GrowthClass.HoldsAbove and exponential bounds,
finding a <= exp(2*eta*n) with exp(eta*n+2*exp(eta*n))/2^a <= exp(-C*n-1) for large n.
-/

module

public import P.Auxiliary.A.AsymptoticTensorRestrictionValuations

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace GrowthClass
variable {O : GrowthClass} {p q : ℝ → ℕ → Prop}

def HoldsAbove (O : GrowthClass) (p : ℝ → ℕ → Prop) : Prop := ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → p C n

theorem HoldsAbove.mono (h : O.HoldsAbove p) (hpq : ∀ C, 1 ≤ C → ∀ n, p C n → q C n) : O.HoldsAbove q :=
  let ⟨f, hf, h⟩ := h
  ⟨f, hf, fun C hC n hn => hpq C hC n (h C hC n hn)⟩

theorem HoldsAbove.conj2 (h : O.HoldsAbove p) (h' : O.HoldsAbove q) : O.HoldsAbove fun C n => p C n ∧ q C n := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  obtain ⟨k, hk, hfg⟩ := O.max f hf g hg
  exact ⟨k, hk, fun C hC n hn => ⟨h C hC n ((hfg C hC).1.trans hn), h' C hC n ((hfg C hC).2.trans hn)⟩⟩

theorem holdsAbove_const_le (O : GrowthClass) (n₁ : ℝ) : O.HoldsAbove fun _ n => n₁ ≤ n :=
  ⟨_, O.const n₁, fun _ _ _ hn => hn⟩

theorem HoldsAbove.scale_transfer_props (h : O.HoldsAbove p) {K : ℝ} (hK : 1 ≤ K) :
    O.HoldsAbove fun C n => K * C ≤ n ∧ ∀ l : ℕ, n ≤ K * l → p (K * C) l := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hfg⟩ := O.max f hf _ (O.const 0)
  obtain ⟨k, hk, hgk⟩ := O.lin g hg K hK
  refine ⟨k, hk, fun C hC n hn => ?_⟩
  have hKC : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hK hC
  have h1 := (hgk C hC).trans hn
  have h2 : 0 ≤ K * g (K * C) := mul_nonneg (zero_le_one.trans hK) (hfg _ hKC).2
  refine ⟨by linarith, fun l hl => h _ hKC l ((hfg _ hKC).1.trans ?_)⟩
  exact le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le hK)

theorem HoldsAbove.scale_same_index (h : O.HoldsAbove p) {K : ℝ} (hK : 1 ≤ K) : O.HoldsAbove fun C n => K * C ≤ n ∧ p (K * C) n :=
  (h.scale_transfer_props hK).mono fun _ _ n hn => ⟨hn.1, hn.2 n (le_mul_of_one_le_left n.cast_nonneg hK)⟩

end GrowthClass

namespace ExponentialEstimates

theorem exp_neg_add_exp_neg_le {a a' b : ℝ} (h : b + 1 ≤ a) (h' : b + 1 ≤ a') :
    Real.exp (-a) + Real.exp (-a') ≤ Real.exp (-b) := by
  have h1 : Real.exp (-a) ≤ Real.exp (-(b + 1)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a') ≤ Real.exp (-(b + 1)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-b) = Real.exp (-(b + 1)) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.add_one_le_exp 1
  have h5 := Real.exp_pos (-(b + 1))
  nlinarith

theorem self_le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (x * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_exp x) n

theorem linear_le_exp_of_large {r η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 2 * r / η ^ 2 ≤ n) : r * n ≤ Real.exp (η * n) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := η * n) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hn
  have h2 := mul_le_mul_of_nonneg_right hn n.cast_nonneg
  have h3 : 0 ≤ η * n := by positivity
  nlinarith

theorem exists_pow_two_decay_bound {η C : ℝ} (hη : 0 < η) (hC : 1 ≤ C) {n : ℕ} (hCLeN3 : C ≤ n) (hn : (9 + 4 / η ^ 2) / η ≤ n) :
    ∃ a : ℕ, (a : ℝ) ≤ Real.exp (2 * (η * n)) ∧
      Real.exp (η * n) * Real.exp (Real.exp (η * n)) ^ 2 / 2 ^ a ≤ Real.exp (-(C * n + 1)) := by
  set E := Real.exp (η * n) with hE
  set b := 1 + C * n + η * n + 2 * E with hb
  have hEtaMulNonneg : 0 ≤ η * n := by positivity
  have hOneLeE : 1 ≤ E := Real.one_le_exp hEtaMulNonneg
  have hEtaMulLeE : η * n ≤ E := self_le_exp _
  have hTwoMulBNonneg : 0 ≤ 2 * b := by positivity
  refine ⟨⌈2 * b⌉₊, (Nat.ceil_lt_add_one hTwoMulBNonneg).le.trans ?_, ?_⟩
  · have h1 : C * n ≤ 2 / η ^ 2 * E := by
      have := Real.quadratic_le_exp_of_nonneg hEtaMulNonneg
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h2 : C * n * η ^ 2 ≤ n * n * η ^ 2 := by gcongr
      nlinarith
    have h2 : 9 + 4 / η ^ 2 ≤ E := by
      rw [div_le_iff₀' hη] at hn
      exact hn.trans hEtaMulLeE
    have h3 : 2 * b + 1 ≤ (9 + 4 / η ^ 2) * E := by
      have : (9 + 4 / η ^ 2) * E = 9 * E + 2 * (2 / η ^ 2 * E) := by ring
      linarith
    rw [two_mul (η * n), Real.exp_add]
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · have h1 : Real.exp b ≤ 2 ^ ⌈2 * b⌉₊ := by
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        linarith [Real.log_two_gt_d9]
      calc Real.exp b ≤ Real.exp (⌈2 * b⌉₊ * (1 / 2)) := Real.exp_le_exp.2 (by linarith [Nat.le_ceil (2 * b)])
        _ ≤ 2 ^ ⌈2 * b⌉₊ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [sq, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hE]
    congr 1
    ring

end ExponentialEstimates

end AuxiliaryTheory
