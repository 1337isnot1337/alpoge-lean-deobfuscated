/- Reading edition
Normalizes integer quadratic relations for τ to primitive form with positive leading
coefficient, notes bound monotonicity, and combines CM field-degree and height estimates
to bound the minimal self-isogeny degree of CM points.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Bounds20

noncomputable section

theorem exists_primitive_quadratic (τ : ℂ) (a0 exists_injective_family_of_distinct_fibers c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (exists_injective_family_of_distinct_fibers : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, b1, c1, k, hk, rfl, rfl, rfl, hp⟩ := ModularUnlikelyIntersections.J.IsogenyArithmetic.exists_primitive_quadratic_factor (b := exists_injective_family_of_distinct_fibers) (c := c0) ha0
  have hQuadratic : (a1 : ℂ) * τ ^ 2 + (b1 : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (b1 : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have ha1NeZero : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne ha1NeZero with h | h
  · refine ⟨-a1, -b1, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -hQuadratic
  · exact ⟨a1, b1, c1, h, hp, hQuadratic⟩

theorem bound_mono5 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    CyclicIsogenyBounds.isogenyBoundFactor A B m ≤ CyclicIsogenyBounds.isogenyBoundFactor A B n := by
  unfold CyclicIsogenyBounds.isogenyBoundFactor
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have hScaleNonneg : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp hScaleNonneg

theorem fourth_pow_le_auxiliary_bound {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d') : ℝ) ^ CyclicIsogenyBounds.k1_2 + C) ^ 4 ≤ hTwoLeX2 A B d C := by
  unfold hTwoLeX2
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d') : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) := by
    exact_mod_cast bound_mono5 hA B (by omega)
  have h3 : (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d') : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ CyclicIsogenyBounds.k1_2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d') : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤
      72 * (d : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ CyclicIsogenyBounds.k1_2 :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d') : ℝ) ^ CyclicIsogenyBounds.k1_2 + C ≤
      8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ CyclicIsogenyBounds.k1_2 + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem self_isogeny_bound_of_cm_height (hr : CMDiscriminantFieldBound) (hh : CMDiscriminantBound) : hTwoLeShift := by
  obtain ⟨C, hCPos, hC⟩ := hh
  refine ⟨C, hCPos, ?_⟩
  intro A B hA hU F hF x hx hRep
  obtain ⟨τ, a0, exists_injective_family_of_distinct_fibers, c0, ha0, hDiscEq, rfl⟩ := hRep
  obtain ⟨a, b, c, ha, hp, hq⟩ := exists_primitive_quadratic (τ : ℂ) a0 exists_injective_family_of_distinct_fibers c0 ha0 hDiscEq
  have hτ : (τ : ℂ) ∈ upperHalf := τ.im_pos
  have hMem : jComplex (τ : ℂ) ∈ F := by rw [jComplex_coe]; exact hx
  obtain ⟨F', hFinrank, hFPrime, hHomogenize, hj, r, hrMap, hR⟩ := hr F hF τ a b c hτ ha hp hq hMem
  have hInUpper : (a : ℂ) * τ ∈ upperHalf := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hrMap, by rw [hR, hD]⟩
  have hC2 := hC A B hA hU F' hFPrime ((a : ℂ) * τ) b (a * c) hInUpper hq' hj hsq
  rw [hD] at hC2
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec.2.1.1 (ModularUnlikelyIntersections.J.cmMatrix a b c κ) τ τ hτ hM
  rw [ModularUnlikelyIntersections.J.IsogenyArithmetic.entryGcd_eq_one_of_primitive hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [jComplex_coe] at hrel
  set g := (ModularUnlikelyIntersections.J.cmMatrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hToNatCast : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hToNatCast]
  have hgLeDisc : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hgLeDisc (le_trans hC2 (fourth_pow_le_auxiliary_bound (by linarith) B hHomogenize hCPos))

end

end ModularUnlikelyIntersections.G.Bounds20

namespace ModularUnlikelyIntersections.G

theorem self_isogeny_statement_of_cm (hr : CMDiscriminantFieldBound) (hh : CMDiscriminantBound) : hTwoLeShift := Bounds20.self_isogeny_bound_of_cm_height hr hh

end ModularUnlikelyIntersections.G
