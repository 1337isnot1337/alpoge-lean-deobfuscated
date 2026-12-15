/- Reading edition
Shows that a point with non-integral x-coordinate has nonzero y-coordinate, and deduces
that torsion points of order a valuation unit have integral x-coordinate under good
reduction hypotheses.
-/

module
public import P.Consequences.L.LocalAdditionEstimatesAtInfinity

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem valuation_nat_cast_le_one (v : Valuation K ℝ≥0) (k : ℕ) : v (k : K) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact v.map_add_le ih (le_of_eq v.map_one)

private theorem WeierstrassCoordinateLaws.Y_ne_zero_of_X_large (h : WeierstrassCoordinateLaws N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a : A} (ha : a ∉ N)
    (hX : 1 < v (X a)) : Y a ≠ 0 := by
  intro hY
  have hc := h.saturated_of_lift_base a ha
  rw [hY] at hc
  have h4 : 4 * X a ^ 3 = g₂ * X a + g₃ := by linear_combination -hc
  have hWitness : v (4 * X a ^ 3) = v (X a) ^ 3 := by
    rw [map_mul, map_pow, show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul, one_mul]
  have hle : v (g₂ * X a + g₃) ≤ v (X a) := by
    apply v.map_add_le
    · rw [map_mul]
      calc v g₂ * v (X a) ≤ 1 * v (X a) := by gcongr
        _ = v (X a) := one_mul _
    · exact hg₃.trans hX.le
  have hlt : v (X a) < v (X a) ^ 3 := by
    calc v (X a) = v (X a) ^ 1 := (pow_one _).symm
      _ < v (X a) ^ 3 := pow_lt_pow_right₀ hX (by norm_num)
  rw [h4] at hWitness
  rw [hWitness] at hle
  exact absurd hle (not_le.mpr hlt)

theorem WeierstrassCoordinateLaws.valuation_x_le_one_of_nsmul_mem (h : WeierstrassCoordinateLaws N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (hLe4 : m • a ∈ N) : v (X a) ≤ 1 := by
  by_contra hX'
  have hX : 1 < v (X a) := not_le.mp hX'
  have hY := h.Y_ne_zero_of_X_large v h2 hg₂ hg₃ ha hX
  have hXStep : X a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hX
    exact absurd hX (not_lt.mpr zero_le_one)
  have hsa : 0 < v (X a / Y a) := v.pos_iff.mpr (div_ne_zero hXStep hY)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hRatioBound5 : m • (a : A ⧸ N) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hLe4
  set d := addOrderOf (a : A ⧸ N)
  have hdm : d ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hRatioBound5
  have hdNonneg : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
  have hout : ∀ k, 0 < k → k < d → k • a ∉ N := by
    intro k hk projHeight_factorial hkLe
    apply nsmul_ne_zero_of_lt_addOrderOf hk.ne' projHeight_factorial
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hkLe
  have hDLe3 : d • a ∈ N := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have hBasicBound : 1 < d := by
    by_contra h1
    have hBasicBound : d = 1 := by omega
    rw [hBasicBound, one_nsmul] at hDLe3
    exact ha hDLe3
  have hMulAux : 1 ≤ v (d : K) := by
    obtain ⟨c, hc⟩ := hdm
    rw [hc, Nat.cast_mul, map_mul] at hm
    calc (1 : ℝ≥0) = v d * v c := hm.symm
      _ ≤ v d * 1 := by gcongr; exact valuation_nat_cast_le_one v c
      _ = v d := mul_one _
  have key : ∀ k, 1 ≤ k → k < d → 1 < v (X (k • a)) ∧
      v (X (k • a) / Y (k • a) - k * (X a / Y a)) < v (X a / Y a) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [one_nsmul, Nat.cast_one, one_mul, sub_self, map_zero]
      exact ⟨hX, hsa⟩
    | succ k hk ih =>
      intro projHeight_factorial
      obtain ⟨hInductionBase, hInductionStep4⟩ := ih (by omega)
      have hkLe := hout k (by omega) (by omega)
      have hOutSucc := hout (k + 1) (by omega) projHeight_factorial
      rw [succ_nsmul] at hOutSucc ⊢
      obtain ⟨hX1, hs1⟩ := h.valuation_x_add_and_ratio_error_lt v h2 hg₂ hg₃ hkLe ha hOutSucc hInductionBase hX
      have hle : v (X (k • a) / Y (k • a)) ≤ v (X a / Y a) := by
        have he : X (k • a) / Y (k • a) =
            (X (k • a) / Y (k • a) - k * (X a / Y a)) + k * (X a / Y a) := by ring
        rw [he]
        apply v.map_add_le hInductionStep4.le
        rw [map_mul]
        calc v (k : K) * v (X a / Y a) ≤ 1 * v (X a / Y a) := by
              gcongr; exact valuation_nat_cast_le_one v k
          _ = v (X a / Y a) := one_mul _
      rw [max_eq_right hle] at hs1
      refine ⟨hX1, ?_⟩
      have he : X (k • a + a) / Y (k • a + a) - ((k + 1 : ℕ) : K) * (X a / Y a) =
          (X (k • a + a) / Y (k • a + a) - X (k • a) / Y (k • a) - X a / Y a) +
            (X (k • a) / Y (k • a) - k * (X a / Y a)) := by
        push_cast
        ring
      rw [he]
      exact v.map_add_lt hs1 hInductionStep4
  obtain ⟨-, hlast⟩ := key (d - 1) (by omega) (by omega)
  have hper := h.periodic ((d - 1) • a) (-a) (by
    rw [sub_neg_eq_add, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hDLe3)
  obtain ⟨hXBound2, hYPow⟩ := h.neg a ha
  rw [hper.1, hper.2, hXBound2, hYPow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hlast
  have he : X a / -Y a - ((d : K) - 1) * (X a / Y a) = -((d : K) * (X a / Y a)) := by
    rw [div_neg]
    ring
  rw [he, v.map_neg, map_mul] at hlast
  have hControl4 : v (X a / Y a) ≤ v (d : K) * v (X a / Y a) := le_mul_of_one_le_left zero_le hMulAux
  exact absurd hlast (not_lt.mpr hControl4)

end ArithmeticResults.DegreeTheory
