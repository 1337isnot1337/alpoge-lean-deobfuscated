/- Reading edition
Computes prime valuations of products, powers, and negatives, and constant terms of
lower node factors. The valuation sum of those constant terms is half of b times the
sum of valuations of the node polynomial evaluations. It also splits a shifted
cofactor power and, under the stated exponent bound, finds a polynomial whose product
with the remaining factor has the stated truncated coefficients and constant term
valuation bound.
Warning: the namespace name `Probabilistic` involves no probability here. The plain
name `hDegreeLe` is the defining equation for the node differences. The shared field
name `radius8` carries no fixed value eight.
-/

module

public import P.Zeta.N.NodeFactorDefinitions
public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

theorem padicValInt_prod (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValInt ℓ (∏ x ∈ s, f x) = ∑ x ∈ s, padicValInt ℓ (f x) := by
  classical
  haveI := Fact.mk ℓ.2
  revert hf
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValInt.mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
    ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem padicValInt_pow (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := padicValInt_prod ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem padicValInt_neg (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem node_sub_ne_zero {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem node_difference_product_eq_prod (v : Fin k) :
    F.nodePolyExceptEval v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
  rw [Polynomial.eval_prod]
  simp

theorem lowerNodeFactor_coeff_zero (b : ℕ) (m : Fin k) :
    (lowerNodeFactor F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold lowerNodeFactor
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem lowerNodeFactor_coeff_zero_ne (b : ℕ) (m : Fin k) : (lowerNodeFactor F b m).coeff 0 ≠ 0 := by
  rw [lowerNodeFactor_coeff_zero]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (node_sub_ne_zero F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem sum_padicVal_lowerNodeFactor (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((lowerNodeFactor F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, padicValInt_neg]
  have h1 : ∀ m, (padicValInt ℓ ((lowerNodeFactor F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have hBelowM : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (node_sub_ne_zero F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [lowerNodeFactor_coeff_zero, padicValInt_prod ℓ _ _ hBelowM, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [padicValInt_pow ℓ (node_sub_ne_zero F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [node_difference_product_eq_prod F v, padicValInt_prod ℓ _ _
      (fun w hw => node_sub_ne_zero F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
      ← Finset.filter_ne', Finset.sum_filter]
  have hsplit : ∀ v w, (if w ≠ v then g v w else 0) =
      (if w < v then g v w else 0) + (if v < w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy w v with h | h | h
    · simp [h, h.ne, (not_lt.2 h.le)]
    · subst h
      simp
    · simp [h, h.ne', (not_lt.2 h.le)]
  have h3 : ∑ v, ∑ w, (if w ≠ v then g v w else 0) =
      2 * ∑ m, ∑ w, (if w < m then g m w else 0) := by
    have hc : ∑ v, ∑ w, (if v < w then g v w else 0) = ∑ v, ∑ w, (if w < v then g v w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hc]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => h2 v), h3]
  ring

theorem shiftedCofactorPow_eq_mul {b i : ℕ} (hBLeI : b ≤ i) (m : Fin k) : shiftedCofactorPow F i m = lowerNodeFactor F b m * remainingNodeFactor F b i m := by
  classical
  have hQ : shiftedCofactorPow F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold shiftedCofactorPow UniformNodeData.nodePolyExcept2
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold lowerNodeFactor remainingNodeFactor
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' hBLeI]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem exists_inverse_truncation (ℓ : Nat.Primes) {b i : ℕ} (hBLeI : b ≤ i) (hi : i ≤ 2 * F.radius8) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.localValuationWeight ℓ m ∧
      ∀ j < b, (remainingNodeFactor F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set nodeDiff : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with hDegreeLe
  have hNodeDiffNe : ∀ s, nodeDiff s ≠ 0 := fun s => node_sub_ne_zero F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := exists_poly_mul_truncation nodeDiff hNodeDiffNe n b
  have hq : remainingNodeFactor F b i m = ∏ s, (Polynomial.X + Polynomial.C (nodeDiff s)) ^ n s := by
    unfold remainingNodeFactor
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, nodeDiff s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (hNodeDiffNe s), ?_, ?_⟩
  · have hd : F.nodePolyExceptEval m = ∏ s : {w : Fin k // w ≠ m}, nodeDiff s := by
      rw [node_difference_product_eq_prod F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [padicValInt_prod ℓ _ _ (fun s _ => pow_ne_zero _ (hNodeDiffNe s))]
    unfold UniformNodeData.localValuationWeight
    rw [hd, padicValInt_prod ℓ _ _ (fun s _ => hNodeDiffNe s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [padicValInt_pow ℓ (hNodeDiffNe s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.radius8) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end ZetaTheory.Probabilistic.StackedRelative
