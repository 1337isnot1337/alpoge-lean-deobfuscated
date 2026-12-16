/- Reading edition
Combines multiplication rules for evaluated homogeneous submodules with monomial
evaluation and denominator power estimates to control weighted terms of the Witt
correction operator.
-/

import P.ExplicitBounds.T.TeichmullerDenominatorCancellation
import P.ExplicitBounds.W.WittProductExactWeightBounds

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section ComputableBounds2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem evaluated_exact_mul_le {ι κ : Type} (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)) (w w' :
    ℝ) :
    evaluatedExactWeight p K n w r * evaluatedExactWeight p K n w' r ≤ evaluatedExactWeight p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, weightedHomog_mul_mem hX hY, (ev K _ r).map_mul X Y⟩

private theorem one_mem_evaluated_exact_zero {ι κ : Type} (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)) :
    (1 : Construction6.TruncWittPoly K n ι) ∈ evaluatedExactWeight p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, mem_exactWeight_iff.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, index_weight_zero2]

private theorem mul_mem_exact_weight_product {ι κ : Type} (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : Construction6.TruncWittPoly K n ι} (hx : x ∈ evaluatedExactWeight p K n w r * weightAtMost p _ K 1
        (a * w))
    (hy : y ∈ evaluatedExactWeight p K n w' r * weightAtMost p _ K 1 (a * w')) :
    x * y ∈ evaluatedExactWeight p K n (w + w') r * weightAtMost p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (evaluated_exact_mul_le r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy) h

private theorem eval_monomial_mem_exact_product {ι κ σ : Type} (r : CoordinateFamily p κ
    (Construction6.TruncWittPoly K n ι))
    (z : CoordinateFamily p σ (Construction6.TruncWittPoly K n ι)) (a : ℝ)
    (hz : ∀ v : CoordIndex fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ evaluatedExactWeight p K n (coordWeight p v) r * weightAtMost p _ K 1 (a * coordWeight p v))
    (I : WittMultiIndex fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ evaluatedExactWeight p K n (indexWeight p 1 I) r * weightAtMost p _ K 1 (a * indexWeight p 1 I) := by
  classical
  have h1 : (1 : Construction6.TruncWittPoly K n ι) ∈ evaluatedExactWeight p K n 0 r * weightAtMost p _ K 1 (a * 0) := by
    rw [← mul_one (1 : Construction6.TruncWittPoly K n ι), mul_zero]
    exact Submodule.mul_mem_mul (one_mem_evaluated_exact_zero r) (one_mem_weight_at_most le_rfl)
  have hCoeffPowMem (v : CoordIndex fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      evaluatedExactWeight p K n (k * coordWeight p v) r * weightAtMost p _ K 1 (a * (k * coordWeight p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact mul_mem_exact_weight_product r a ih (hz v)
  have key (s : Finset (CoordIndex fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      evaluatedExactWeight p K n (∑ v ∈ s, (I v : ℝ) * coordWeight p v) r *
        weightAtMost p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * coordWeight p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_exact_weight_product r a (hCoeffPowMem v (I v)) ih
  have e : indexWeight p 1 I = ∑ v ∈ I.support, (I v : ℝ) * coordWeight p v := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem pow_mem_weight_at_most_of_index_weight_le {ι κ : Type} {a : ℝ} {Q : Construction6.TruncWittPoly K n ι}
    (hn : 0 < n)
    {I : WittMultiIndex fun _ : κ => n} {x : ℕ} (hI : indexWeight p 1 I ≤ x)
    (hQ : Q ∈ weightAtMost p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - natIndexWeight p I)) ∈ weightAtMost p _ K 1 (n * a * (x - indexWeight p 1 I)) := by
  have hL := nat_weight_le_of_index_weight_le hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine weight_at_most_mono6 (le_of_eq ?_) (pow_mem_weight_le hQ _)
  push_cast [hL, index_weight_eq_nat_weight_mul_scale, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end ComputableBounds2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem correction_relation_weight_bound {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (hDenNeZero5 : Construction6.denominatorPower p K n (β := β) den ≠ 0) {b : ℕ} {A : Construction6.TruncWittPoly K n
        (α ⊕ β)} (htLeB : t ≤ b)
    (hA : A ∈ weightAtMost p _ K 1 b) (hV : Construction6.vanishesOnGraph p K n den num A) :
    Construction6.denominatorPower p K n (β := β) den ^ (n * (b - t)) * clearedTaylorOperator p K n den num
        t A ∈
      Construction6.relationSubmodule p K n t b (Construction6.clearedFractionVector p K n den num) * weightAtMost p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (denominatorWittVector p K n (β := β) den).coeff 0 ∈
      weightAtMost p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using denominator_coeff_weight_le (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : WittMultiIndex (fun _ : α ⊕ β => n) → Construction6.TruncWittPoly K n (α ⊕ β) := fun I => D p K I A *
    ((denominatorWittVector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - natIndexWeight p I)) *
      ev K _ (denominatorCorrection p K n den num) (monomial I 1)) with hf
  have hDenPowMul : Construction6.denominatorPower p K n (β := β) den ^ (n * (b - t)) * clearedTaylorOperator p K
      n den num t A =
      ∑ I ∈ indicesWeightBelow2 p (fun _ : α ⊕ β => n) t, f I := by
    rw [clearedTaylorOperator_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := nat_weight_le_of_index_weight_le hn (mem_indicesWeightBelow_iff2.1 hI).le
    have hLBound := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) htLeB)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - natIndexWeight p I) =
        n * (p ^ (n - 1) * b - natIndexWeight p I) := by
      zify [htLeB, hL, hLBound]
      ring
    simp only [hf, Construction6.denominatorPower, denominatorWittVector]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b)
    (fun I => indexWeight p 1 I < t) f
  have hLowWeightFilter : (indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b).filter (fun I => indexWeight p 1 I < t) =
      indicesWeightBelow2 p _ t := by
    ext I
    rw [Finset.mem_filter, mem_indicesWeightAtMost_iff, mem_indicesWeightBelow_iff2]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast htLeB), h⟩⟩
  rw [hLowWeightFilter, correction_identity den num hn hDenNeZero5 hA hV] at hsplit
  rw [hDenPowMul, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, mem_indicesWeightAtMost_iff, not_lt] at hI
  obtain ⟨hIMem, hIWeight⟩ := hI
  have hm := eval_monomial_mem_exact_product (Construction6.clearedFractionVector p K n den num)
      (denominatorCorrection p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [denominatorCorrection]
      · simpa [coordWeight, h, mul_assoc] using
          direction_coeff_mem_relation_product den num hden hnum l v.2) I
  have hWeightBound : evaluatedExactWeight p K n (indexWeight p 1 I) (Construction6.clearedFractionVector p K n den num) ≤
      Construction6.relationSubmodule p K n t b (Construction6.clearedFractionVector p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).symm ▸ hIWeight,
      mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).symm ▸ hIMem⟩
  have hy := mul_mem_weightAtMost (deriv_mem_weightedDegLe I hA) (pow_mem_weight_at_most_of_index_weight_le hn hIMem hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' hWeightBound le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := indexWeight_nonneg (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * indexWeight p 1 I + ((b : ℝ) - indexWeight p 1 I + n * c * (b - indexWeight p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (denominatorCorrection p K n den num) (monomial I 1) * (D p K I A *
      (denominatorWittVector p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - natIndexWeight p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => weight_at_most_mono6 hle (mul_mem_weightAtMost hx hy)) hx

end ArithBounds.WittRegularity
