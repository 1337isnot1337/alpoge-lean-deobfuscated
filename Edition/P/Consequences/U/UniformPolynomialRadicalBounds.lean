/- Reading edition
P.M25951 · One constant for all polynomials of bounded degree and bounded coefficients

The hypotheses are lower bounds for radicals in which the constant c > 0 depends on the
polynomial. In the third theorem the hypothesis says: for every integer polynomial f that is
separable over ℚ and every ε > 0 there is c > 0 with
  c |m|^(deg f − 1 − ε) ≤ rad(f(m))   for all integers m with m ≠ 0 and f(m) ≠ 0.

The conclusion replaces 1/c by a natural number K(e, H, n) that works for every such f of degree
e with all coefficients of absolute value at most H, and for ε = 1/(n + 1).

Two steps give this (source lines 73–87).
  For one f and one n, divide by c and round 1/c up to a natural number k(f, n) (lines 30–34 and
  78–82). For f that is not separable the proof puts k(f, n) = 0, and nothing is claimed for it.
  An integer polynomial of degree at most e with coefficients in [−H, H] is determined by e + 1
  integers from a finite set. So there are finitely many of them (lines 12–23), and the largest
  k(f, n) among them serves as K(e, H, n) (lines 25–28 and 85–87).

The other two theorems do the same for the homogenized polynomial F(a, b) at coprime integers a
and b. Line 40 treats rad(b F(a, b)) with exponent deg f − 1 − ε, where b F(a, b) ≠ 0. Line 56
treats rad(F(a, b)) with exponent deg f − 2 − ε, where F(a, b) ≠ 0.

P.M66548 uses the third theorem for n! as a product of factorials. The polynomials needed there
are X(X − 1) and X(X − 1)⋯(X − 99).
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private theorem finite_int_polynomials_of_bounds (e H : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ e ∧ ∀ i, |f.coeff i| ≤ (H : ℤ)}.Finite := by
  refine Set.Finite.of_injOn (f := fun f : ℤ[X] => fun i : Fin (e + 1) => f.coeff i)
    (t := Set.pi Set.univ fun _ => Set.Icc (-(H : ℤ)) H) ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · intro f hf i _
    exact abs_le.mp (hf.2 i)
  · intro f hf g hg hfg
    ext i
    by_cases hi : i ≤ e
    · exact congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.1 (by omega))]

private theorem exists_uniform_polynomial_bound (g : ℤ[X] → ℕ) (e H : ℕ) :
    ∃ M : ℕ, ∀ f : ℤ[X], f.natDegree ≤ e → (∀ i, |f.coeff i| ≤ (H : ℤ)) → g f ≤ M := by
  obtain ⟨M, hM⟩ := ((finite_int_polynomials_of_bounds e H).image g).bddAbove
  exact ⟨M, fun f he hH => hM ⟨f, ⟨he, hH⟩, rfl⟩⟩

private theorem le_ceil_recip_mul_of_mul_le {c X R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : c * X ≤ R) :
    X ≤ (⌈1 / c⌉₊ : ℝ) * R := by
  calc X = 1 / c * (c * X) := by field_simp
    _ ≤ 1 / c * R := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (⌈1 / c⌉₊ : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR

private theorem le_of_le_nat_mul_of_le {X R : ℝ} {k K : ℕ} (hR : 0 ≤ R) (hkLe25 : k ≤ K) (h : X ≤ (k : ℝ) * R) :
    X ≤ (K : ℝ) * R :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkLe25) hR)

theorem exists_uniform_radical_with_denom (h : RadicalHeightBound) : ∃ K : ℕ → ℕ → ℕ → ℕ, HomogeneousRadicalWithDenominator K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        le_ceil_recip_mul_of_mul_le hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_uniform_polynomial_bound (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => le_of_le_nat_mul_of_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_uniform_homogeneous_radical (h : BinaryFormRadicalLowerBound) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, HomogeneousRadicalBound K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (abcRadical (homogenizedEval2 f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        le_ceil_recip_mul_of_mul_le hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_uniform_polynomial_bound (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => le_of_le_nat_mul_of_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_uniform_eval_radical_bound (h : PolynomialValueRadicalLowerBound) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
        |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ (k : ℝ) * (abcRadical (f.eval m).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ m hm h0 =>
        le_ceil_recip_mul_of_mul_le hc (Nat.cast_nonneg _) (hC m hm h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_uniform_polynomial_bound (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH m hm h0 => le_of_le_nat_mul_of_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep m hm h0)⟩

end ArithmeticResults
