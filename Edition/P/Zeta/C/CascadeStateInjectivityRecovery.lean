/- Reading edition
Proves that two bounded integer sequences representing cascade levels agree at every index
up to the top level whenever their initial terms are bounded multiples of the total scale,
all modular quotient sums coincide, and their top-level quotients by the auxiliary factor
are equal. Warning: `hXSecond` is the nonnegativity of the initial multiplier, `hSubOneUnit`
and `hYAux` are its upper bounds; none is a second term, a unit, or an auxiliary fact.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.Local2.ModularCascade.StateRecovery

open ZetaTheory.Local2.ModularCascade

theorem eq_of_carry_digits_and_last_quotient_eq (S : ScaleConditions) (x y : ℕ → ℤ)
    (hx0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.totalVGram ∧ x 0 = S.Ω * v) (hy0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.totalVGram ∧ y 0 = S.Ω * v)
    (hx : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ x j ∧ x j < S.N j) (hy : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ y j ∧ y j < S.N j)
    (hH : ∀ j < S.r, ((x j / S.P + x (j + 1) : ℤ) : ZMod (S.carryModulus j)) = ((y j / S.P + y (j + 1) : ℤ) : ZMod (S.carryModulus j)))
    (hC : x S.r / S.w = y S.r / S.w) :
    ∀ j ≤ S.r, x j = y j := by
  have hP : (0 : ℤ) < S.P := by have := S.hTwoLeP; omega
  have hw : (0 : ℤ) < S.w := by exact_mod_cast S.hWPos6
  have hr := S.hOneLeR4
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (S.P : ℤ) ^ (S.r - 1) * S.w := ⟨_, rfl⟩
  have hMPos : 0 < M := by rw [hM]; positivity
  have hOmegaEqPM : (S.Ω : ℤ) = S.P * M := by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [ScaleConditions.Ω, hM]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have hMDvd : ∀ j, M ∣ (S.carryModulus j : ℤ) := fun j =>
    ⟨(S.P : ℤ) ^ (S.a + (S.r - j) * (S.υ + 1)), by simp only [ScaleConditions.carryModulus, hM]; push_cast; ring⟩
  have hS0Eq : (S.carryModulus 0 : ℤ) = M * S.totalVGram := by
    simp only [ScaleConditions.carryModulus, ScaleConditions.totalVGram, hM, Nat.sub_zero]
    push_cast
    ring
  have hN : ∀ j, (S.N j : ℤ) = S.P * S.carryModulus j := fun j => by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [ScaleConditions.N, ScaleConditions.carryModulus, ScaleConditions.Ω]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have hDvdStepDiff : ∀ j < S.r, (S.carryModulus j : ℤ) ∣ (y j / S.P + y (j + 1)) - (x j / S.P + x (j + 1)) := fun j hj =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hH j hj)
  obtain ⟨xMultiplier, hXSecond, hSubOneUnit, hvx⟩ := hx0
  obtain ⟨yMultiplier, hYNonneg, hYAux, hvy⟩ := hy0
  have hInitialQuotients : x 0 / S.P = M * xMultiplier ∧ y 0 / S.P = M * yMultiplier :=
    ⟨by rw [hvx, hOmegaEqPM, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne',
      by rw [hvy, hOmegaEqPM, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne'⟩
  have hModDiffLtP : ∀ a b : ℤ, |a % S.P - b % S.P| < S.P := fun a b => by
    have h1 := Int.emod_nonneg a hP.ne'
    have h2 := Int.emod_lt_of_pos a hP
    have h3 := Int.emod_nonneg b hP.ne'
    have h4 := Int.emod_lt_of_pos b hP
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hDiffDivisibility : ∀ k, 1 ≤ k → k ≤ S.r → ((S.P : ℤ) ^ (S.r - k) * S.w ∣ x k - y k) ∧
      ∀ i, 1 ≤ i → i < k → x i % S.P = y i % S.P := by
    intro k hOneLeK
    induction k, hOneLeK using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, fun i hi hi' => absurd hi' (by omega)⟩
      have h := (hMDvd 0).trans (hDvdStepDiff 0 (by omega))
      rw [hInitialQuotients.1, hInitialQuotients.2] at h
      have e : x 1 - y 1 = M * (yMultiplier - xMultiplier) - ((M * yMultiplier + y (0 + 1)) - (M * xMultiplier + x (0 + 1))) := by ring
      rw [← hM, e]
      exact dvd_sub (dvd_mul_right _ _) h
    | succ k hk ih =>
      intro hSuccLeR
      obtain ⟨hDiffDvd, ihr⟩ := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, S.r = k + 1 + t := ⟨S.r - (k + 1), by omega⟩
      have e1 : S.r - k = t + 1 := by omega
      have e2 : S.r - (k + 1) = t := by omega
      have hPredEqAdd : S.r - 1 = k + t := by omega
      rw [e1] at hDiffDvd
      rw [e2]
      have hh := hDvdStepDiff k (by omega)
      have ex := Int.emod_def (x k) S.P
      have hEmodY := Int.emod_def (y k) S.P
      have key : (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) =
          (x k - y k) + S.P * ((y k / S.P + y (k + 1)) - (x k / S.P + x (k + 1))) := by
        linear_combination ex - hEmodY
      have hQ : (S.P : ℤ) ^ (t + 1) * S.w ∣ (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) := by
        rw [key]
        refine dvd_add hDiffDvd ?_
        have hPowMulDvdPM : (S.P : ℤ) ^ (t + 1) * S.w ∣ S.P * M :=
          ⟨(S.P : ℤ) ^ k, by rw [hM, hPredEqAdd]; ring⟩
        exact hPowMulDvdPM.trans (mul_dvd_mul_left _ ((hMDvd k).trans hh))
      have hPQ : (S.P : ℤ) ∣ (S.P : ℤ) ^ (t + 1) * S.w := ⟨(S.P : ℤ) ^ t * S.w, by ring⟩
      have he : x k % S.P - y k % S.P = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ?_ (hModDiffLtP _ _)
        have h := hPQ.trans hQ
        have e : x k % S.P - y k % S.P =
            ((x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1))) + S.P * (x (k + 1) - y (k + 1)) := by
          ring
        rw [e]
        exact dvd_add h (dvd_mul_right _ _)
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [he, zero_sub] at hQ
        have e : (S.P : ℤ) ^ (t + 1) * S.w = S.P * ((S.P : ℤ) ^ t * S.w) := by ring
        rw [e, dvd_neg] at hQ
        exact (mul_dvd_mul_iff_left hP.ne').1 hQ
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact ihr i hi h
        · subst h
          linarith
  obtain ⟨hdr, hres⟩ := hDiffDivisibility S.r hr le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hdr
  have htop : x S.r = y S.r := by
    have ex := Int.emod_def (x S.r) S.w
    have hEmodY := Int.emod_def (y S.r) S.w
    have h1 := Int.emod_nonneg (x S.r) hw.ne'
    have h2 := Int.emod_lt_of_pos (x S.r) hw
    have h3 := Int.emod_nonneg (y S.r) hw.ne'
    have h4 := Int.emod_lt_of_pos (y S.r) hw
    have e : x S.r - y S.r = x S.r % S.w - y S.r % S.w := by
      rw [hC] at ex
      linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hdr (by rw [e]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have hReverseEq : ∀ k ≤ S.r, x (S.r - k) = y (S.r - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using htop
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ : ∃ j, S.r - (k + 1) = j := ⟨_, rfl⟩
      have hj1 : S.r - k = j + 1 := by omega
      rw [hj]
      have hnext := ih (by omega)
      rw [hj1] at hnext
      have hh := hDvdStepDiff j (by omega)
      rw [hnext, add_sub_add_right_eq_sub] at hh
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [hInitialQuotients.1, hInitialQuotients.2, hS0Eq, ← mul_sub] at hh
        have hDiffZero := Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left hMPos.ne').1 hh)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hvx, hvy]
        have : xMultiplier = yMultiplier := by linarith
        rw [this]
      · obtain ⟨hx1, hx2⟩ := hx j hpos (by omega)
        obtain ⟨hy1, hy2⟩ := hy j hpos (by omega)
        have hModulusPos : (0 : ℤ) < S.carryModulus j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (S.carryModulus j))
        have hXDivLtModulus : x j / S.P < S.carryModulus j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hx2)
        have hYDivLtModulus : y j / S.P < S.carryModulus j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hy2)
        have hXDivNonneg := Int.ediv_nonneg hx1 hP.le
        have hYDivNonneg := Int.ediv_nonneg hy1 hP.le
        have hq := Int.eq_zero_of_abs_lt_dvd hh (abs_lt.2 ⟨by linarith, by linarith⟩)
        have hr' := hres j hpos (by omega)
        have ex := Int.emod_def (x j) S.P
        have hEmodY := Int.emod_def (y j) S.P
        have hq' : x j / S.P = y j / S.P := by linarith
        rw [hq'] at ex
        linarith
  intro j hj
  have h := hReverseEq (S.r - j) (by omega)
  rwa [Nat.sub_sub_self hj] at h

end ZetaTheory.Local2.ModularCascade.StateRecovery
