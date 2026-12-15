/- Reading edition
Proves power relations among nonzero reals and that algebraic elements have powers equal
to uniformiser powers, then extends a discretely valued subfield with uniformiser to
contain any finite set.
-/

module
public import P.AbelianHeights.U.UniformizedFormRescalingStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling
open Dual Polynomial
open scoped NNReal

private theorem pow_sub_eq_of_mul_pow_eq {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem exists_pow_eq_zpow_of_finrank (s : FinitePlace5) (L : Subfield AlgebraicNumbers3) (π : AlgebraicNumbers3) (hUnif2 : RepresentsWithOpposite s s.v L π)
    (E : IntermediateField L AlgebraicNumbers3) [FiniteDimensional L E] {y : AlgebraicNumbers3} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold RepresentsWithOpposite at hUnif2
  obtain ⟨-, hPiNe16, -, hCompLast⟩ := hUnif2
  have hvPiNe : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNe16
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have hMinpolyDeg : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → AlgebraicNumbers3 := fun i => algebraMap L AlgebraicNumbers3 (p.coeff i) * y ^ i with ha
  have hSumZero : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L AlgebraicNumbers3 (p.coeff i)) = s.v π ^ m := fun i hi =>
    hCompLast _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra hNonzero
    push_neg at hNonzero
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (hNonzero i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [hSumZero, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨m768693, hmi⟩ := hcoeff i hci
  obtain ⟨expJ, hExpJ⟩ := hcoeff j hcj
  have heq' : s.v π ^ m768693 * s.v y ^ i = s.v π ^ expJ * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, hExpJ] using heq
  have hiLeD : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hjLeD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, m768693 - expJ, pow_sub_eq_of_mul_pow_eq hvPiNe hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, expJ - m768693, pow_sub_eq_of_mul_pow_eq hvPiNe hvy heq'.symm h⟩

public theorem exists_discrete_subfield_extension : ExtendRepresentingSubfield := by
  intro s L π C hUnif2
  classical
  let E := IntermediateField.adjoin L (C : Set AlgebraicNumbers3)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with hNSpec
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have hValPow : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, hk, hkProp, m, hm⟩ := exists_pow_eq_zpow_of_finrank s L π hUnif2 E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial hk hkProp
    exact ⟨m * l, by rw [hNSpec, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold RepresentsWithOpposite at hUnif2
  obtain ⟨hPiMem, hPiNe16, hPiVal, -⟩ := hUnif2
  have hvPiNe : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNe16
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, hyVal⟩ ⟨z, hz, hz0, hzVal⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 hz0,
        by rw [map_mul, mul_pow, hyVal, hzVal, zpow_add₀ hvPiNe]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, hyVal⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, hyVal, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hNMem : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, hPiMem⟩, hPiNe16, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ hNMem))
  obtain ⟨y₀, hy₀, hy0NeZero, hyZeroValPow⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, hyOneNe, hy1Val, he0, hy1Prop⟩ : ∃ (y₁ : AlgebraicNumbers3) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero hy0NeZero, by rw [map_inv₀, inv_pow, hyZeroValPow, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, hy0NeZero, hyZeroValPow, h, hdvd⟩
  have hyOneValLt : s.v y₁ < 1 := by
    by_contra hNegOne2
    push_neg at hNegOne2
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ hNegOne2
    rw [hy1Val, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' hPiVal (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set AlgebraicNumbers3) hc, ?_⟩
  unfold RepresentsWithOpposite
  refine ⟨hy₁, hyOneNe, hyOneValLt, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := hValPow y hy hy0
  obtain ⟨q, rfl⟩ := hy1Prop m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← hy1Val, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling
