/- Reading edition
P.M46334 · Why the root height bound costs [F : ℚ] log 2

Divide a nonzero polynomial by its leading coefficient. This preserves both its roots
and the projective height of its coefficient tuple (lines 167–185).

At a place v write M for the largest coefficient absolute value and r for v(α).
Monicity gives M ≥ 1. If r > 1, move the leading term to the other side of the
degree n relation. The triangle inequality gives rⁿ ≤ M(1 + r + ⋯ + rⁿ⁻¹),
so r − 1 < M and r ≤ 2M. The positive root of X² − X − 1 already exceeds M = 1
at the real place. At a nonarchimedean place one term bounds the sum, giving
rⁿ ≤ M rⁿ⁻¹ and hence r ≤ M (lines 28–82).

Only the archimedean factors contribute a 2. Their total weight is the field
degree [F : ℚ], so taking logs adds [F : ℚ] log 2 (lines 111–165).
-/

module
public import P.Vojta.H.HeightInequalityStatements

@[expose] public section

namespace ArithmeticCore.V.Bounded2

open Height Finset Module

section LocalRootBounds

variable {K : Type*} [Field K]

theorem one_le_iSup_abs_coeff_of_monic (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i : Fin (N + 1) => v (c i)) (Fin.last N)
  simpa [hc] using h

theorem abs_coeff_le_iSup (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ N) :
    v (c i) ≤ ⨆ j : Fin (N + 1), v (c j) :=
  le_ciSup (f := fun j : Fin (N + 1) => v (c j)) (Finite.bddAbove_range _) ⟨i, by omega⟩

theorem pow_eq_neg_sum_of_monic_relation {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) : α ^ N = -∑ i ∈ range N, c i * α ^ i := by
  rw [sum_range_succ, hc, one_mul] at h
  linear_combination h

theorem root_le_two_mul_iSup_abs_coeff (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ 2 * ⨆ i : Fin (N + 1), v (c i) := by
  have hM := one_le_iSup_abs_coeff_of_monic v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    linarith
  rw [max_eq_left hr.le]
  set r := v α
  have hbound : r ^ N ≤ M * ∑ i ∈ range N, r ^ i :=
    calc r ^ N = v (α ^ N) := (v.map_pow α N).symm
      _ = v (∑ i ∈ range N, c i * α ^ i) := by rw [pow_eq_neg_sum_of_monic_relation hc h, v.map_neg]
      _ ≤ ∑ i ∈ range N, v (c i * α ^ i) := v.sum_le _ _
      _ = ∑ i ∈ range N, v (c i) * r ^ i := sum_congr rfl fun i _ => by rw [v.map_mul, v.map_pow]
      _ ≤ ∑ i ∈ range N, M * r ^ i := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (abs_coeff_le_iSup v c (by simp at hi; omega)) (by positivity)
      _ = M * ∑ i ∈ range N, r ^ i := (mul_sum _ _ _).symm
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  have hPowMulSubLe : r ^ N * (r - 1) ≤ M * (r ^ N - 1) :=
    calc r ^ N * (r - 1) ≤ (M * ∑ i ∈ range N, r ^ i) * (r - 1) :=
          mul_le_mul_of_nonneg_right hbound (by linarith)
      _ = M * (r ^ N - 1) := by rw [mul_assoc, geom_sum_mul]
  have hlt : r - 1 < M := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hrN.le
    linarith
  linarith

theorem nonarch_root_le_iSup_abs_coeff (v : AbsoluteValue K ℝ) (hNonarch : IsNonarchimedean v)
    {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have hM := one_le_iSup_abs_coeff_of_monic v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    exact hM
  rw [max_eq_left hr.le]
  have hLeadingPower := pow_eq_neg_sum_of_monic_relation hc h
  set r := v α
  rcases N with _ | N
  · simp at hLeadingPower
  obtain ⟨i, hi, hle⟩ :=
    hNonarch.finset_image_add_of_nonempty (fun i => c i * α ^ i) (s := range (N + 1)) ⟨0, by simp⟩
  have hi' : i ≤ N := by simp at hi; omega
  have hbound : r ^ (N + 1) ≤ M * r ^ N :=
    calc r ^ (N + 1) = v (α ^ (N + 1)) := (v.map_pow α _).symm
      _ = v (∑ i ∈ range (N + 1), c i * α ^ i) := by rw [hLeadingPower, v.map_neg]
      _ ≤ v (c i * α ^ i) := hle
      _ = v (c i) * r ^ i := by rw [v.map_mul, v.map_pow]
      _ ≤ M * r ^ N := mul_le_mul (abs_coeff_le_iSup v c (by omega))
          (pow_le_pow_right₀ hr.le hi') (by positivity) (by linarith)
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  rw [pow_succ] at hbound
  nlinarith

end LocalRootBounds

section ProductOverPlaces

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem finite_mul_support_nonarch_abs_values (x : K) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max ((v : AbsoluteValue K ℝ) x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact (AdmissibleAbsValues.hasFiniteMulSupport hx).comp (g := fun t : ℝ => max t 1) (by simp)

theorem finite_mul_support_iSup_abs_coeff {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) := by
  have heq : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i)) =
      fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i : Fin (N + 1), max ((v : AbsoluteValue K ℝ) (c i)) 1 := by
    funext v
    have h1 := one_le_iSup_abs_coeff_of_monic (v : AbsoluteValue K ℝ) hc
    exact le_antisymm (ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _)
      (ciSup_le fun i => max_le (abs_coeff_le_iSup (v : AbsoluteValue K ℝ) c i.is_le) h1)
  rw [heq]
  exact Function.HasFiniteMulSupport.iSup fun i => finite_mul_support_nonarch_abs_values (c i)

theorem mul_height_root_le_of_monic_relation {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    mulHeight₁ α ≤ 2 ^ totalWeight K * mulHeight (fun e : Fin (N + 1) => c e) := by
  have hb : (fun e : Fin (N + 1) => c e) ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last N)
    simp [hc] at this
  rw [mulHeight₁_eq, mulHeight_eq hb]
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : Fin (N + 1), v (c i) := fun v =>
    zero_le_one.trans (one_le_iSup_abs_coeff_of_monic v hc)
  have hArchProduct : (Multiset.map (fun v : AbsoluteValue K ℝ => max (v α) 1)
      AdmissibleAbsValues.archAbsVal).prod ≤ 2 ^ totalWeight K *
      (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
        AdmissibleAbsValues.archAbsVal).prod :=
    calc _ ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => 2 * ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => zero_le_one.trans (le_max_right _ _))
            (fun v _ => root_le_two_mul_iSup_abs_coeff v hc h)
      _ = _ := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), max ((v : AbsoluteValue K ℝ) α) 1 ≤
      ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) :=
    finprod_le_finprod₀ (finite_mul_support_nonarch_abs_values α)
      (fun v => zero_le_one.trans (le_max_right _ _)) (finite_mul_support_iSup_abs_coeff hc)
      (fun v => nonarch_root_le_iSup_abs_coeff _
        (AdmissibleAbsValues.isNonarchimedean _ v.2) hc h)
  have hCoeffSupProdNonneg : 0 ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
      AdmissibleAbsValues.archAbsVal).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hnn v
  calc _ ≤ (2 ^ totalWeight K * (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod) *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) :=
        mul_le_mul hArchProduct hnon (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (by positivity) hCoeffSupProdNonneg)
    _ = _ := mul_assoc _ _ _

end ProductOverPlaces

theorem log_height_root_le_of_monic_relation {F : Type*} [Field F] [NumberField F] {N : ℕ} {c : ℕ → F}
    (hc : c N = 1) {α : F} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    logHeight₁ α ≤ logHeight (fun e : Fin (N + 1) => c e) + finrank ℚ F * Real.log 2 := by
  have key := mul_height_root_le_of_monic_relation hc h
  rw [NumberField.totalWeight_eq_finrank] at key
  have h1 := one_le_mulHeight₁ α
  have h2 : (0 : ℝ) < 2 ^ finrank ℚ F := by positivity
  have hpos : 0 < mulHeight (fun e : Fin (N + 1) => c e) :=
    pos_of_mul_pos_right (by linarith) h2.le
  rw [logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight₁ α) ≤ Real.log (2 ^ finrank ℚ F * mulHeight (fun e : Fin (N + 1) => c e)) :=
        Real.log_le_log (by linarith) key
    _ = _ := by
        rw [Real.log_mul h2.ne' hpos.ne', Real.log_pow]
        ring

theorem root_height_bound2 : RootHeightStatement := by
  intro F _ _ p α hp hRoot
  have ha : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  set c : ℕ → F := fun i => p.leadingCoeff⁻¹ * p.coeff i
  have hc : c p.natDegree = 1 := by
    simp only [c, Polynomial.coeff_natDegree]
    exact inv_mul_cancel₀ ha
  have hsum : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i = 0 := by
    have : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i =
        p.leadingCoeff⁻¹ * ∑ i ∈ range (p.natDegree + 1), p.coeff i * α ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [c, mul_assoc]
    rw [this, ← Polynomial.eval_eq_sum_range, hRoot, mul_zero]
  have hNormalizedCoeffs : (p.leadingCoeff⁻¹ • fun e : Fin (p.natDegree + 1) => p.coeff e) =
      fun e : Fin (p.natDegree + 1) => c e := by
    funext e
    simp [c, smul_eq_mul]
  rw [← logHeight_smul_eq_logHeight _ (inv_ne_zero ha), hNormalizedCoeffs]
  exact log_height_root_le_of_monic_relation hc hsum

end ArithmeticCore.V.Bounded2
