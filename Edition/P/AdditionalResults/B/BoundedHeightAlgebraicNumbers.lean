/- Reading edition
Defines when an element is a root of a nonzero integer polynomial with degree and
coefficients bounded by n, and proves closure, norm, denominator, and computable-bound
properties for such elements.
-/

import P.AdditionalResults.H.HeightsEmbeddingsAndMinimalPolynomials
import P.AdditionalResults.S.SizeFiltrationsAndBoundedPolynomials

namespace Computable2

open NumberField Module

def IsBoundedAlgebraic2 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop := ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ n ∧
  (∀ i, (P.coeff i).natAbs ≤ n) ∧ Polynomial.aeval z P = 0

variable {K L : Type} {m n : ℕ}

theorem IsBoundedAlgebraic2.mono [CommRing K] {z : K} (h : IsBoundedAlgebraic2 m z) (k : m ≤ n) : IsBoundedAlgebraic2 n z := by
  obtain ⟨P, a, b, c, d⟩ := h
  exact ⟨P, a, b.trans k, fun i => (c i).trans k, d⟩

theorem IsBoundedAlgebraic2.scaled_adjoint_product_nonneg [CommRing K] {z : K} (h : IsBoundedAlgebraic2 n z) : 1 ≤ n := by
  obtain ⟨P, a, -, c, -⟩ := h
  exact (Int.natAbs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 a)).trans_le (c _)

theorem IsBoundedAlgebraic2.map [CommRing K] [CommRing L] {z : K} (h : IsBoundedAlgebraic2 n z) (σ : K →+* L) : IsBoundedAlgebraic2 n (σ z) := by
  obtain ⟨P, a, b, c, d⟩ := h
  exact ⟨P, a, b, c, (Polynomial.aeval_algHom_apply σ.toIntAlgHom z P).trans ((congrArg σ d).trans (map_zero σ))⟩

variable [Field K] [Field L]

theorem sizeAtMost_ringHom_iff (σ : K →+* L) {z : K} : IsBoundedAlgebraic2 n (σ z) ↔ IsBoundedAlgebraic2 n z := by
  refine ⟨fun ⟨P, a, b, c, d⟩ => ⟨P, a, b, c, σ.injective ?_⟩, fun h => h.map σ⟩
  rw [map_zero, ← d]
  exact (Polynomial.aeval_algHom_apply σ.toIntAlgHom z P).symm

theorem IsBoundedAlgebraic2.inv2 {z : K} (h : IsBoundedAlgebraic2 n z) : IsBoundedAlgebraic2 n z⁻¹ ∧ IsBoundedAlgebraic2 n (-z) := by
  obtain ⟨P, a, b, c, d⟩ := id h
  have e (i) : (P.comp (.C (-1) * .X)).coeff i = P.coeff i * (-1) ^ i := Polynomial.comp_C_mul_X_coeff
  refine ⟨?_, P.comp (.C (-1) * .X), ?_, ?_, fun i => by
    rw [e]
    simpa [Int.natAbs_mul, Int.natAbs_pow] using c i, ?_⟩
  · rcases eq_or_ne z 0 with rfl | o
    · rwa [_root_.inv_zero]
    let _ := invertibleOfNonzero o
    exact ⟨P.reverse, by simpa using a, P.reverse_natDegree_le.trans b,
      fun i => by rw [Polynomial.coeff_reverse]; exact c _,
      (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℤ K) z P).2 d⟩
  · rwa [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (by simp))]
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i o => by
      rw [e, Polynomial.coeff_eq_zero_of_natDegree_lt (b.trans_lt o), zero_mul]
  · rw [Polynomial.aeval_comp]
    simpa using d

theorem IsBoundedAlgebraic2.den {z : K} (h : IsBoundedAlgebraic2 n z) : IsIntegral ℤ (n.factorial * z) := by
  obtain ⟨P, a, -, c, d⟩ := h
  obtain ⟨m, m₀, l, i, -⟩ := IntegralityLemmas.exists_denom_and_conj_bound_of_root a c d
  obtain ⟨r, e⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) l
  rw [e, mul_comm m, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast r).mul i

theorem IsBoundedAlgebraic2.le {z : ℂ} (h : IsBoundedAlgebraic2 n z) :
    ‖z‖ ≤ n + 1 ∧ (z ≠ 0 → 1 ≤ (n + 1) * ‖z‖) ∧ IsIntegral ℤ (n.factorial * z) := by
  have k {z : ℂ} (h : IsBoundedAlgebraic2 n z) : ‖z‖ ≤ n + 1 := by
    obtain ⟨P, a, -, c, d⟩ := h
    exact_mod_cast IntegralityLemmas.norm_root_le8 a c d
  refine ⟨k h, fun o => ?_, h.den⟩
  have := k h.inv2.1
  rwa [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.2 o)] at this

theorem IsBoundedAlgebraic2.norm_bounds {z : K} (h : IsBoundedAlgebraic2 n z) (φ : K →+* ℂ) :
    ‖φ z‖ ≤ n + 1 ∧ (z ≠ 0 → 1 ≤ (n + 1) * ‖φ z‖) :=
  ⟨(h.map φ).le.1, fun o => (h.map φ).le.2.1 ((map_ne_zero φ).2 o)⟩

theorem sizeAtMost_of_pow_eq_one {z : K} (o : n ≠ 0) (e : z ^ n = 1) : IsBoundedAlgebraic2 (n + 2) z := by
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero o) (1 : ℤ),
    (Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := n) (r := 1)).trans_le (Nat.le_add_right ..),
    fun j => ?_, by simp [e]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  split_ifs <;> simp

theorem isIntegral_factorial_sq_mul_root {R : Polynomial K} {w : K} (p : R ≠ 0) (s : ∀ i, IsBoundedAlgebraic2 n (R.coeff i)) (r : R.IsRoot w) :
    IsIntegral ℤ ((n.factorial * n.factorial : ℕ) * w) := by
  obtain ⟨Q, hQ⟩ : Polynomial.C (n.factorial : K) * R ∈
      Polynomial.lifts (algebraMap (integralClosure ℤ K) K) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      ⟨⟨_, (s i).den⟩, by rw [Polynomial.coeff_C_mul]; rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ
  have h1 := isIntegral_leadingCoeff_smul Q w (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_mul, r.eq_zero, mul_zero])
  have h2 : IsIntegral ℤ (Q.leadingCoeff • w) := isIntegral_trans _ h1
  have h3 : algebraMap _ K Q.leadingCoeff = n.factorial * R.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_map_of_injective (f := algebraMap (integralClosure ℤ K) K)
      Subtype.val_injective, hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have h4 : IsIntegral ℤ (n.factorial * R.leadingCoeff⁻¹) := (s R.natDegree).inv2.1.den
  have h5 := h4.mul h2
  rw [Algebra.smul_def, h3] at h5
  have hLeadNe7 := Polynomial.leadingCoeff_ne_zero.2 p
  convert h5 using 1
  push_cast
  field_simp

theorem norm_root_le_of_small_coeffs {R : Polynomial ℂ} {w : ℂ} (p : R ≠ 0) (s : ∀ i, IsBoundedAlgebraic2 n (R.coeff i)) (r : R.IsRoot w) :
    ‖w‖ ≤ (n + 1) * (n + 1) + 1 := by
  have h3 : ‖w‖ < (R.cauchyBound : ℝ) := r.norm_lt_cauchyBound p
  refine h3.le.trans ?_
  have hLeadNe7 := Polynomial.leadingCoeff_ne_zero.2 p
  have l : 1 ≤ (n + 1) * ‖R.leadingCoeff‖ := (s R.natDegree).le.2.1 hLeadNe7
  have u : (Finset.range R.natDegree).sup (‖R.coeff ·‖₊) ≤ n + 1 := Finset.sup_le fun i _ => by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (s i).le.1
  rw [← NNReal.coe_le_coe] at u
  rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, add_le_add_iff_right,
    coe_nnnorm, div_le_iff₀ (norm_pos_iff.2 hLeadNe7)]
  refine u.trans ?_
  push_cast
  have : (0 : ℝ) ≤ n + 1 := by positivity
  nlinarith

theorem sizeAtMost_of_bounded_embeddings [NumberField K] (x : K) (d : finrank ℚ K ≤ n) (m₀ : m ≠ 0) (l : m ≤ n)
    (i : IsIntegral ℤ (m * x)) (c : ∀ b : K →+* ℂ, ‖b x‖ ≤ n) :
    IsBoundedAlgebraic2 (n + (n * n * 2 * (n * n)) ^ n) x := by
  obtain ⟨P, p, q, r, s⟩ := IntegralityLemmas.exists_bounded_minpoly m₀ (l.trans (Nat.le_mul_self n)) i d fun φ => by
    rw [map_mul, norm_mul, Nat.cast_mul]
    exact mul_le_mul (by simpa using l) (c φ) (norm_nonneg _) (by positivity)
  exact ⟨P, p, by omega, fun i => (r i).trans (by omega), s⟩

theorem exists_bound_of_bounded_embeddings : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (L : Type) [Field L] [NumberField L] (n m : ℕ) (x : L),
    finrank ℚ L ≤ n → m ≠ 0 → m ≤ n → IsIntegral ℤ (m * x) → (∀ b : L →+* ℂ, ‖b x‖ ≤ n) →
      IsBoundedAlgebraic2 (Φ n) x := by
  obtain ⟨Φ, a, b⟩ := exists_growth_bound2 (Φ := fun n => n + (n * n * 2 * (n * n)) ^ n) (by fun_prop)
  exact ⟨Φ, a, fun L _ _ n m x d m₀ l i c => (sizeAtMost_of_bounded_embeddings x d m₀ l i c).mono (b n n le_rfl)⟩

variable [CharZero K]

theorem sizeAtMost_ratCast {q : ℚ} (h : q.den ≤ n) (k : q.num.natAbs ≤ n) : IsBoundedAlgebraic2 n (q : K) := by
  have d : (q.den : ℤ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have n₀ : Polynomial.C (q.den : ℤ) * Polynomial.X + Polynomial.C (-q.num) ≠ 0 := fun o => by
    have := Polynomial.natDegree_linear (b := -q.num) d
    rw [o] at this
    exact zero_ne_one this
  refine ⟨_, n₀, (Polynomial.natDegree_linear d).trans_le (q.pos.trans_le h), fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    rcases i with _ | _ | i <;> simp [h, k]
  · have : (q.den : K) * q = q.num := by exact_mod_cast q.den_mul_eq_num
    simp [this]

theorem isBoundedAlgebraic_intCast {a : ℤ} (h : 1 ≤ n) (k : a.natAbs ≤ n) : IsBoundedAlgebraic2 n (a : K) := by
  simpa using sizeAtMost_ratCast (K := K) (q := a) (by simpa using h) (by simpa using k)

theorem isBoundedAlgebraic_natCast {a : ℕ} (h : 1 ≤ n) (k : a ≤ n) : IsBoundedAlgebraic2 n (a : K) := by
  simpa using isBoundedAlgebraic_intCast (K := K) (a := a) h (by simpa using k)

theorem IsBoundedAlgebraic2.indexWeight {z : K} (h : IsBoundedAlgebraic2 n z) : IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ n := by
  obtain ⟨P, a, b, -, d⟩ := h
  have a' := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  rw [← Polynomial.aeval_map_algebraMap ℚ] at d
  exact ⟨IsAlgebraic.isIntegral ⟨_, a', d⟩, (Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z a' d)).trans (Polynomial.natDegree_map_le.trans b)⟩

theorem adjoin_finrank_le_of_small (T : Finset K) (h : ∀ z ∈ T, IsBoundedAlgebraic2 n z) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set K)) ∧
      finrank ℚ (IntermediateField.adjoin ℚ (T : Set K)) ≤ (n + 1) ^ T.card := by
  classical
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).indexWeight.1, ?_⟩
  induction T using Finset.induction_on with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty]; simp
  | insert z T o ih =>
    obtain ⟨a, b⟩ := (h z (Finset.mem_insert_self ..)).indexWeight
    rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_insert_of_notMem o, pow_succ']
    exact (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul
      ((IntermediateField.adjoin.finrank a).trans_le (b.trans n.le_succ)) (ih fun y m => h y (Finset.mem_insert_of_mem m)))

theorem exists_numberField_model3 (T : Finset K) (h : ∀ z ∈ T, IsBoundedAlgebraic2 n z) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : L →+* K) (y : K → L),
      finrank ℚ L ≤ (n + 1) ^ T.card ∧ ∀ z ∈ T, e (y z) = z ∧ IsBoundedAlgebraic2 n (y z) := by
  classical
  obtain ⟨f, d⟩ := adjoin_finrank_le_of_small T h
  let L := IntermediateField.adjoin ℚ (T : Set K)
  have : NumberField L := {}
  refine ⟨L, inferInstance, this, algebraMap L K, fun z => if m : z ∈ L then ⟨z, m⟩ else 0, d,
    fun z m => ?_⟩
  have e : z ∈ L := IntermediateField.subset_adjoin _ _ m
  simp only [dite_eq_left e]
  exact ⟨rfl, (sizeAtMost_ringHom_iff (algebraMap L K)).1 (h z m)⟩

omit [Field K] [Field L] [CharZero K]

theorem exists_bound_sum_prod : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) (s : Finset ι)
    (t : ι → Finset κ) (x : ι → κ → K), s.card ≤ n →
      (∀ i ∈ s, (t i).card ≤ n ∧ ∀ k ∈ t i, IsBoundedAlgebraic2 n (x i k)) → IsBoundedAlgebraic2 (Φ n) (∑ i ∈ s, ∏ k ∈ t i, x i k) := by
  classical
  obtain ⟨Φ, a, b⟩ := exists_bound_of_bounded_embeddings
  obtain ⟨Ψ, a', b'⟩ := exists_growth_bound2 (Φ := fun n => Φ ((n + 1) ^ (n * n) + n.factorial ^ n + n * (n + 1) ^ n))
    (a.1.comp (by fun_prop))
  refine ⟨Ψ, a', fun K _ _ n ι κ s t x c h => ?_⟩
  let T := s.biUnion fun i => (t i).image (x i)
  have hT : ∀ z ∈ T, IsBoundedAlgebraic2 n z := by
    simp only [T, Finset.mem_biUnion, Finset.mem_image]
    rintro _ ⟨i, m, k, o, rfl⟩
    exact (h i m).2 k o
  obtain ⟨L, _, _, e, y, d, hy⟩ := exists_numberField_model3 T hT
  have g (i) (m : i ∈ s) (k) (o : k ∈ t i) :=
    hy _ (Finset.mem_biUnion.2 ⟨i, m, Finset.mem_image_of_mem _ o⟩)
  have q : ∑ i ∈ s, ∏ k ∈ t i, x i k = e (∑ i ∈ s, ∏ k ∈ t i, y (x i k)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i m => ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun k o => (g i m k o).1.symm
  rw [q]
  refine ((b L _ (n.factorial ^ n) _ ?_ (by positivity) (by omega) ?_ fun σ => ?_).mono
    (b' n n le_rfl)).map e
  · exact (d.trans (Nat.pow_le_pow_right n.succ_pos ((Finset.card_biUnion_le_card_mul _ _ n fun i m =>
      Finset.card_image_le.trans (h i m).1).trans (Nat.mul_le_mul_right n c)))).trans
        (le_add_right (le_add_right le_rfl))
  · rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun i m => ?_
    rw [← Nat.sub_add_cancel (h i m).1, pow_add, Nat.cast_mul, mul_assoc, Nat.cast_pow _ (t i).card,
      ← Finset.prod_const, ← Finset.prod_mul_distrib, Nat.sub_add_cancel (h i m).1]
    exact (isIntegral_natCast _).mul (IsIntegral.prod _ fun k o => (g i m k o).2.den)
  · rw [map_sum]
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ ((n + 1 : ℝ) ^ n) fun i m => ?_).trans ?_)
    · rw [map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k o => ((g i m k o).2.norm_bounds σ).1).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by simp) (h i m).1
    · rw [nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ c).trans (Nat.le_add_left ..)

theorem exists_bound_field_ops : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (x y : K), IsBoundedAlgebraic2 n x → IsBoundedAlgebraic2 n y →
    IsBoundedAlgebraic2 (Φ n) (x + y) ∧ IsBoundedAlgebraic2 (Φ n) (x - y) ∧ IsBoundedAlgebraic2 (Φ n) (x * y) ∧ IsBoundedAlgebraic2 (Φ n) (x / y) ∧
      ∀ k ≤ n, IsBoundedAlgebraic2 (Φ n) (x ^ k) := by
  classical
  obtain ⟨Φ, a, b⟩ := exists_bound_sum_prod
  obtain ⟨Ψ, a', b'⟩ := exists_growth_bound2 (Φ := fun n => Φ (n + 2)) (a.1.comp (by fun_prop))
  have l (n) : n ≤ n + 2 := Nat.le_add_right ..
  refine ⟨Ψ, a', fun K _ _ n => ?_⟩
  have add {x y : K} (p : IsBoundedAlgebraic2 n x) (q : IsBoundedAlgebraic2 n y) : IsBoundedAlgebraic2 (Ψ n) (x + y) := by
    simpa using (b K (n + 2) Bool Unit .univ (fun _ => .univ) (fun i _ => cond i x y) (by simp) fun i _ =>
      ⟨by simp, fun _ _ => by cases i; exacts [q.mono (l n), p.mono (l n)]⟩).mono (b' n n le_rfl)
  have mul {x y : K} (p : IsBoundedAlgebraic2 n x) (q : IsBoundedAlgebraic2 n y) : IsBoundedAlgebraic2 (Ψ n) (x * y) := by
    simpa using (b K (n + 2) Unit Bool .univ (fun _ => .univ) (fun _ i => cond i x y) (by simp) fun _ _ =>
      ⟨by simp, fun i _ => by cases i; exacts [q.mono (l n), p.mono (l n)]⟩).mono (b' n n le_rfl)
  refine fun x y p q => ⟨add p q, sub_eq_add_neg x y ▸ add p q.inv2.2, mul p q,
    div_eq_mul_inv x y ▸ mul p q.inv2.1, fun k e => ?_⟩
  simpa using (b K (n + 2) Unit ℕ .univ (fun _ => .range k) (fun _ _ => x) (by simp) fun _ _ =>
    ⟨by simpa using e.trans (l n), fun _ _ => p.mono (l n)⟩).mono (b' n n le_rfl)

theorem exists_separation_bound : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (x y : K) (φ : K →+* ℂ),
    IsBoundedAlgebraic2 n x → IsBoundedAlgebraic2 n y → x ≠ y → 1 ≤ Φ n * ‖φ x - φ y‖ := by
  obtain ⟨Φ, a, b⟩ := exists_bound_field_ops
  obtain ⟨Ψ, a', b'⟩ := exists_growth_bound2 (Φ := fun n => Φ n + 1) (tailComplementSum.add a.1 (.const 1))
  refine ⟨Ψ, a', fun K _ _ n x y φ p q o => ?_⟩
  rw [← map_sub]
  refine (((b K n x y p q).2.1.norm_bounds φ).2 (sub_ne_zero.2 o)).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact_mod_cast b' n n le_rfl

theorem exists_root_size_bound : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P ≠ 0 → P.natDegree ≤ n → (∀ i, IsBoundedAlgebraic2 n (P.coeff i)) → P.IsRoot z → IsBoundedAlgebraic2 (Φ n) z := by
  classical
  obtain ⟨Φ, a, b⟩ := exists_bound_of_bounded_embeddings
  obtain ⟨Ψ, a', b'⟩ := exists_growth_bound2 (Φ := fun n => Φ ((n + 1) ^ (n + 1) * n + n.factorial * n.factorial +
    ((n + 1) * (n + 1) + 1))) (a.1.comp (by fun_prop))
  refine ⟨Ψ, a', fun K _ _ n P z p d s r => ?_⟩
  obtain ⟨L, _, _, e, y, f, hy⟩ := exists_numberField_model3 (n := n) ((Finset.range (n + 1)).image P.coeff) (by
    simp only [Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    exact s i)
  replace f : finrank ℚ L ≤ (n + 1) ^ (n + 1) :=
    f.trans (Nat.pow_le_pow_right n.succ_pos (Finset.card_image_le.trans (by simp)))
  obtain ⟨Q, hQ⟩ : P ∈ Polynomial.lifts e := (Polynomial.lifts_iff_coeff_lifts P).2 fun i => by
    rcases le_or_gt i n with c | c
    · exact ⟨_, (hy _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))).1⟩
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt c)]⟩
  rw [Polynomial.coe_mapRingHom] at hQ
  clear hy
  subst hQ
  have q : Q ≠ 0 := fun k => p (by simp [k])
  let _ := e.toAlgebra
  have r' : Polynomial.aeval z Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact r
  have i : IsIntegral L z := IsAlgebraic.isIntegral ⟨Q, q, r'⟩
  let M := IntermediateField.adjoin L {z}
  have := IntermediateField.adjoin.finiteDimensional i
  have : NumberField M := NumberField.of_module_finite L M
  let w : M := IntermediateField.AdjoinSimple.gen L z
  have p' : Q.map (algebraMap L M) ≠ 0 := Polynomial.map_ne_zero q
  have s' (j) : IsBoundedAlgebraic2 n ((Q.map (algebraMap L M)).coeff j) := by
    have := s j
    rw [Polynomial.coeff_map, sizeAtMost_ringHom_iff] at this ⊢
    exact this
  have r'' : (Q.map (algebraMap L M)).IsRoot w := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    refine (algebraMap M K).injective ?_
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact r'
  refine ((b M _ (n.factorial * n.factorial) w ?_ (by positivity) (by omega) (isIntegral_factorial_sq_mul_root p' s' r'')
    fun σ => ?_).mono (b' n n le_rfl)).map (algebraMap M K)
  · rw [← finrank_mul_finrank ℚ L M]
    refine (Nat.mul_le_mul f ((IntermediateField.adjoin.finrank i).trans_le ?_)).trans
      (le_add_right (le_add_right le_rfl))
    rw [Polynomial.natDegree_map] at d
    exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero L z q r')).trans d
  · refine (norm_root_le_of_small_coeffs (n := n) (Polynomial.map_ne_zero (f := σ) p') (fun j => ?_) (r''.map)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (s' j).map σ
    · exact_mod_cast Nat.le_add_left ..

end Computable2
