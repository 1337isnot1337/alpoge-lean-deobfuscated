/- Reading edition
Proves arithmetic existence lemmas choosing widths, levels and multiples so that a flagged
box bound at suitable parameters upgrades to the global flagged box bound, and so that a
divisible width fits a target range.
-/

module
public import P.Auxiliary.F.FlaggedBoxBoundMonotonicity

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ScaleBounds5
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section

variable {V : Val} {Frame2 : Frame} {T h i N N' τ u v : ℕ}

lemma exists_dyadic_global_box_reduction (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (h2 : 16 * N' ≤ 2 ^ T) (hu : (τ + T) ^ 12 ≤ u)
    (hWitness : N' * u ≤ v) (hv' : v ≤ 2 ^ T) : ∃ W k, k ≤ T / 4 + 4 ∧ W * 2 ^ k ≤ 24576 * N' ∧ ∀ p : BoxBudget,
      Frame2.Flat i (i + p.f670928) h → FlaggedBoxBound Frame2 T h i p W (2 ^ k) k u →
      GlobalFlaggedBoxBound Frame2 T h i (p + ⟨0, 10 ^ 19 * v, 10 ^ 19 * v, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := ⟨_, rfl⟩
  have hN' : 0 < N' := by have := Nat.one_le_two_pow (n := T / 2 + 1); omega
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog (by norm_num) _
  have hPowTwoLe : 2 ^ m ≤ 32 * N' := by have := pow_two_clog_le_double (a := 16 * N') (by omega); rw [hm]; omega
  have hMLeT : m ≤ T := hm ▸ Nat.clog_le_of_le_pow h2
  obtain ⟨η, hη⟩ : ∃ η, η = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (η + 3) / 2 := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * η) ≤ 64 * N' := by
    have : 2 ^ (2 * η) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have e2 : 16 * N' ≤ 2 ^ (2 * η) := m1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hPowTwoThetaLe : 2 ^ (2 * θ) ≤ 8 * 2 ^ η := by
    calc 2 ^ (2 * θ) ≤ 2 ^ (η + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 * 2 ^ η := by rw [pow_add]; ring
  have hThreePowLe : 3 * 2 ^ η ≤ 2 ^ (2 * θ) :=
    calc 3 * 2 ^ η ≤ 2 ^ (η + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTwoPowEta : 2 ^ (2 * η) = 2 ^ η * 2 ^ η := by rw [two_mul, pow_add]
  have hTwoPowTheta : 2 ^ (2 * θ) = 2 ^ θ * 2 ^ θ := by rw [two_mul, pow_add]
  have hSixPowLeN : 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 3072 * N' :=
    calc 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 6 * 2 ^ η * (8 * 2 ^ η) := Nat.mul_le_mul_left _ hPowTwoThetaLe
      _ = 48 * 2 ^ (2 * η) := by rw [hTwoPowEta]; ring
      _ ≤ 3072 * N' := by omega
  have tags : ∀ a, a ≤ 3 * T → a ^ 5 ≤ u := fun a ha =>
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right T (by omega))) 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 12 := (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ u := hu
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, ?_, fun p hF H => ?_⟩
  · calc 3 * (2 * 2 ^ η) * (2 * 2 ^ θ) * 2 ^ (θ + 2) = 8 * (6 * 2 ^ η * 2 ^ (2 * θ)) := by
          rw [hTwoPowTheta, pow_add]; ring
      _ ≤ 24576 * N' := by omega
  have hBoxTheta := flagged_box_double_exponent (η := θ) (m := 3072 * v) (W := 3 * (2 * 2 ^ η)) (N := 3 * 2 ^ η) (τ := η) hThreePowLe
    (tags _ (by omega))
    (calc 3 * (2 * 2 ^ η) * 2 ^ (2 * θ) * u = 6 * 2 ^ η * 2 ^ (2 * θ) * u := by ring
      _ ≤ 3072 * N' * u := Nat.mul_le_mul_right u hSixPowLeN
      _ ≤ 3072 * v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hWitness)
    (flagged_box_params_antitone H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have hBoxEta := flagged_box_double_exponent (η := η) (m := 192 * v) (W := 3) (N := 16 * N') (τ := T) e2 (tags _ (by omega))
    (calc 3 * 2 ^ (2 * η) * u ≤ 3 * (64 * N') * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 3 e1)
      _ = 192 * (N' * u) := by ring
      _ ≤ 192 * v := Nat.mul_le_mul_left _ hWitness) hBoxTheta
  refine global_flagged_box_budget_mono (global_flagged_box_of_three_boxes (m := v) hT hN h1 hu hWitness hv' hBoxEta) ?_ ?_
  all_goals have hAddEq : ∀ p q : BoxBudget, p + q = ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ :=
    fun _ _ => rfl
  · simp only [BoxBudget.Le, hAddEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · simpa only [hAddEq, Nat.add_zero] using hF

lemma exists_dvd_scaled_width {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have T1 : 1 < T := by omega
  have hPowLeTPow : x ^ L ≤ T ^ (2 * x) :=
    calc x ^ L ≤ (2 ^ x) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le L
      _ = (2 ^ L) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T ^ 2) ^ x := Nat.pow_le_pow_left (by
          calc 2 ^ L ≤ 2 ^ (Nat.log 2 T + 1) := Nat.pow_le_pow_right (by norm_num) hL
            _ = 2 * 2 ^ Nat.log 2 T := by rw [pow_succ]; ring
            _ ≤ 2 * T := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
            _ ≤ T ^ 2 := by nlinarith) x
      _ = T ^ (2 * x) := by rw [← pow_mul, mul_comm]
  have hXPowPos5 : 0 < x ^ L := pow_pos hx L
  have hPowMulLeU : x ^ L * n ≤ u :=
    calc x ^ L * n ≤ T ^ (2 * x) * T ^ (C + 10) :=
          Nat.mul_le_mul hPowLeTPow (hn.trans (Nat.le_self_pow (by omega) T))
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
  have d0 : 0 < x ^ L * n := Nat.mul_pos hXPowPos5 n0
  refine ⟨(u / (x ^ L * n) + 1) * n, dvd_mul_left _ _, ?_, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := u) d0
    nlinarith
  · have := Nat.div_mul_le_self u (x ^ L * n)
    nlinarith
  · refine Nat.le_of_mul_le_mul_left ?_ hXPowPos5
    have h5 : C * (2 * T) ^ 5 ≤ T ^ (C + 10) :=
      calc C * (2 * T) ^ 5 ≤ T ^ C * (T * T) ^ 5 :=
            Nat.mul_le_mul (Nat.lt_pow_self T1).le (Nat.pow_le_pow_left (by nlinarith) 5)
        _ = T ^ (C + 10) := by ring
    have := Nat.lt_div_mul_add (a := u) d0
    calc x ^ L * (C * (2 * T) ^ 5) ≤ T ^ (2 * x) * T ^ (C + 10) := Nat.mul_le_mul hPowLeTPow h5
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
      _ ≤ x ^ L * ((u / (x ^ L * n) + 1) * n) := by nlinarith

end
end AuxiliaryTheory.SignedSumProduct.ScaleBounds5
