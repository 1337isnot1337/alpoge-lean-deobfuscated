/- Reading edition
P.M62777 · Why does P(x) = n! have only finitely many solutions when deg P ≥ 2?

Here P has integer coefficients, x is an integer and n a natural number. Let d ≥ 2 be the
degree of P, a its leading coefficient and b the next one. In the code d = e + 2. The three
hypotheses are the identity of P.M13568, the bound of P.M04098 for perfect powers, and the
inequality of P.M19354 for every ε > 0, with a constant K for each ε. Only
the case ε = 1/d of the last one is used.

With c = d^d a^(d − 1) and z = dax + b, a solution of P(x) = n! satisfies c · n! = z^d + R(z),
where deg R ≤ d − 2. For P = x² − 1 this is 4 · n! = (2x)² − 4. The main step bounds n by a
number that does not depend on x (source lines 72–95). There are three cases.
- R(z) = 0. Then c · n! = z^d, and P.M04098 gives n < 2|c| (lines 75–77).
- R(z) ≠ 0 and z = 0. Then |c| n! = |R(0)|, so n ≤ |R(0)| (lines 78–83).
- Both are nonzero. Write Z = |z|. If S is the sum of the absolute values of the coefficients
  of R, then |R(z)| ≤ S Z^(d − 2), as Z ≥ 1 (lines 11–20). P.M19354 gives
    Z^d ≤ K (Z · |R(z)| · |c| · 4^n)^(1 + 1/d).

Why this bounds Z (lines 35–50). Raise the inequality to the power d. The left side is Z^(d²).
On the right Z · |R(z)| ≤ S Z^(d − 1) is raised to the power d + 1, which gives Z^(d² − 1).
One factor Z is left over, so
  Z ≤ K^d (S |c|)^(d + 1) · 4^(n(d + 1)).
Both the degree bound d − 2 and the choice ε = 1/d enter here. With a remainder of degree
d − 1 the right side would contain Z^(d(d + 1)), and nothing would follow.

Back to n (lines 51–56, 69–71 and 84–95). From n! ≤ |c| n! ≤ (1 + S) Z^d we get n! ≤ A · Bⁿ with
B = 4^(d(d + 1)) and A independent of x and n. Factorials grow faster than that, so n is
bounded. For each of the finitely many n, the nonconstant polynomial P − n! has finitely many
integer roots (lines 96–107).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open Polynomial Filter
open scoped Nat

private lemma exists_abs_eval_le_mul_pow {R : ℤ[X]} {m : ℕ} (hR : R.natDegree ≤ m) :
    ∃ S : ℤ, 0 ≤ S ∧ ∀ z : ℤ, z ≠ 0 → |R.eval z| ≤ S * |z| ^ m := by
  refine ⟨∑ i ∈ Finset.range (m + 1), |R.coeff i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun z hz => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Int.one_le_abs hz) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (abs_nonneg _)

private lemma bound_of_power_inequalities {e n : ℕ} {K S Z r C T F : ℝ} (hDataZ : 1 ≤ Z) (hS : 0 ≤ S)
    (hr₀ : 0 ≤ r) (hr : r ≤ S * Z ^ e) (hC : 1 ≤ C) (hT : 0 ≤ T) (hF₀ : 0 ≤ F)
    (hF : C * F ≤ Z ^ (e + 2) + r)
    (hK : Z ^ (e + 2) ≤ K * (Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) :
    F ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3)) ^ (e + 2) *
      (T ^ ((e + 3) * (e + 2))) ^ n := by
  have hZPos : 0 < Z := one_pos.trans_le hDataZ
  have hProdNonneg : 0 ≤ Z * r * C * T ^ n := by positivity
  have hK₀ : 0 ≤ K := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le
      (Real.rpow_nonneg hProdNonneg (1 + 1 / ((e + 2 : ℕ) : ℝ)))
    linarith [pow_pos hZPos (e + 2)]
  have hPowEq : ((Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) ^ (e + 2) =
      (Z * r * C * T ^ n) ^ (e + 3) := by
    rw [← Real.rpow_mul_natCast hProdNonneg, ← Real.rpow_natCast _ (e + 3)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hK (e + 2)
  rw [mul_pow, hPowEq] at h₁
  have h₂ : Z * Z ^ ((e + 1) * (e + 3)) ≤
      K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n * Z ^ ((e + 1) * (e + 3)) :=
    calc Z * Z ^ ((e + 1) * (e + 3)) = (Z ^ (e + 2)) ^ (e + 2) := by ring
      _ ≤ K ^ (e + 2) * (Z * r * C * T ^ n) ^ (e + 3) := h₁
      _ ≤ K ^ (e + 2) * (Z * (S * Z ^ e) * C * T ^ n) ^ (e + 3) := by gcongr
      _ = _ := by ring
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity)
  have hZPowLe : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ hDataZ (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC
    _ ≤ (1 + S) * Z ^ (e + 2) := by nlinarith
    _ ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n) ^ (e + 2) := by
        gcongr
    _ = _ := by ring

theorem polynomial_factorial_finite_of_bounds : PolynomialFactorialFiniteOfBounds := by
  intro hDepression hPerfectPower hbound P hP
  obtain ⟨R, hDegR, hR⟩ := hDepression P hP
  obtain ⟨e, he⟩ : ∃ e, P.natDegree = e + 2 := ⟨P.natDegree - 2, by omega⟩
  rw [he] at hDegR hR
  have ha : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  have hc : ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.leadingCoeff ^ (e + 2 - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ ha)
  generalize ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.leadingCoeff ^ (e + 2 - 1) = c at hR hc
  obtain ⟨S, hSNonneg, hS⟩ := exists_abs_eval_le_mul_pow (m := e) (R := R) (by omega)
  obtain ⟨K, hK⟩ := hbound (1 / ((e + 2 : ℕ) : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| Nat.eventually_mul_pow_lt_factorial_sub
    ⌈(1 + (S : ℝ)) * (K ^ (e + 2) * (S * |(c : ℝ)|) ^ (e + 3)) ^ (e + 2)⌉₊
    (4 ^ ((e + 3) * (e + 2))) 0
  have key : ∀ (z : ℤ) (n : ℕ), c * n ! = z ^ (e + 2) + R.eval z →
      n ≤ N + 2 * c.natAbs + (R.eval 0).natAbs := by
    intro z n h
    by_cases hr : R.eval z = 0
    · have := hPerfectPower c z (e + 2) n (by omega) hc (by rw [h, hr, add_zero])
      omega
    by_cases hz : z = 0
    · subst hz
      have h' := congrArg Int.natAbs h
      rw [zero_pow (by omega), zero_add, Int.natAbs_mul, Int.natAbs_natCast] at h'
      have := Nat.self_le_factorial n
      nlinarith [Int.natAbs_pos.mpr hc]
    have hF : |c| * (n ! : ℤ) ≤ |z| ^ (e + 2) + |R.eval z| := by
      rw [← Nat.abs_cast, ← abs_mul, h, ← abs_pow]
      exact abs_add_le _ _
    have hn := bound_of_power_inequalities (Z := |(z : ℝ)|) (r := |((R.eval z : ℤ) : ℝ)|) (T := 4)
      (C := |(c : ℝ)|) (S := (S : ℝ)) (F := (n ! : ℝ)) (by exact_mod_cast Int.one_le_abs hz)
      (by exact_mod_cast hSNonneg) (abs_nonneg _) (by exact_mod_cast hS z hz)
      (by exact_mod_cast Int.one_le_abs hc) (by norm_num) (by positivity) (by exact_mod_cast hF)
      (by exact_mod_cast hK z (R.eval z) c (e + 2) n (by omega) hz hr hc h.symm)
    by_contra! hlt
    have hN' := (Nat.cast_lt (α := ℝ)).mpr (hN n (by omega))
    push_cast [Nat.sub_zero] at hN'
    exact (hn.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))).not_gt hN'
  have hfin : ∀ k : ℤ, {x : ℤ | P.eval x = k}.Finite := fun k => by
    refine (finite_setOfPred_isRoot (p := P - C k) fun h0 => ?_).subset fun x hx => ?_
    · have := natDegree_sub_C (p := P) (a := k)
      rw [h0, natDegree_zero] at this
      omega
    · simp [IsRoot, show P.eval x = k from hx]
  refine ((Set.finite_Iic (N + 2 * c.natAbs + (R.eval 0).natAbs)).biUnion fun n _ =>
    (hfin (n ! : ℤ)).prod (Set.finite_singleton n)).subset ?_
  rintro ⟨x, n⟩ hs
  simp only [Set.mem_ofPred_eq] at hs
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Iic]
  exact ⟨n, key _ n (by rw [← hs]; exact hR x), hs, rfl⟩

end ArithmeticResults
