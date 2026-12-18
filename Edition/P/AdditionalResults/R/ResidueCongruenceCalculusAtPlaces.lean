/- Reading edition
Defines when a function-field element reduces to a constant at a place, shows this is
compatible with sums, differences, products and powers, and derives pole-order and
Weierstrass-type reduction consequences.
-/

import P.AdditionalResults.S.SinglePoleFunctionsAndDerivations
import P.AdditionalResults.P.PlaneCurvePointsAndBezoutBounds
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : IndexSet k Φ} {a b x y : Φ} {c d : k}

def consistentBlockSum (v : IndexSet k Φ) (a : Φ) (c : k) : Prop := v.OrderGE (a - algebraMap k Φ c) 1
theorem consistentBlockSum.dominatesIterates_map_iff (h : consistentBlockSum v a c) : v.OrderGE a 0 := by simpa using (h.mono zero_le_one).add (v.ordGe_zero_algebraMap c)
theorem consistentBlockSum_algebraMap (v : IndexSet k Φ) (c : k) : consistentBlockSum v (algebraMap k Φ c) c := by simp [consistentBlockSum]
theorem consistentBlockSum_zero_iff : consistentBlockSum v a 0 ↔ v.OrderGE a 1 := by simp [consistentBlockSum]
theorem consistentBlockSum.add (h : consistentBlockSum v a c) (h' : consistentBlockSum v b d) : consistentBlockSum v (a + b) (c + d) := by
  simpa only [consistentBlockSum, map_add, add_sub_add_comm] using IndexSet.OrderGE.add h h'
theorem consistentBlockSum.sub2 (h : consistentBlockSum v a c) (h' : consistentBlockSum v b d) : consistentBlockSum v (a - b) (c - d) := by
  simpa only [consistentBlockSum, map_sub, sub_sub_sub_comm a b] using IndexSet.OrderGE.sub2 h h'
theorem consistentBlockSum.mul (h : consistentBlockSum v a c) (h' : consistentBlockSum v b d) : consistentBlockSum v (a * b) (c * d) := by
  have h1 := IndexSet.OrderGE.add (IndexSet.OrderGE.mul h h'.dominatesIterates_map_iff) ((v.ordGe_zero_algebraMap c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem consistentBlockSum.pow (h : consistentBlockSum v a c) (n : ℕ) : consistentBlockSum v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [consistentBlockSum]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem consistentBlockSum.eq (h : consistentBlockSum v a c) (h' : consistentBlockSum v a d) : c = d := by
  have h1 := IndexSet.OrderGE.sub2 h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.ordGe_one_algebraMap_iff, sub_eq_zero] at h1
theorem consistentBlockSum.scaleParameter (h : consistentBlockSum v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.ord2 a = 0 := by
  have h1 : ¬ v.OrderGE a 1 := fun e => c0 (h.eq (consistentBlockSum_zero_iff.2 e))
  have h2 := (dominatesIterates_iff_le_of_nonpos v le_rfl).1 h.dominatesIterates_map_iff
  rw [v.ordGe_iff, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem order_add_eq_of_higher_order (a0 : a ≠ 0) (h : v.OrderGE b (v.ord2 a + 1)) : a + b ≠ 0 ∧ v.ord2 (a + b) = v.ord2 a := by
  have h1 : ¬ v.OrderGE (a + b) (v.ord2 a + 1) := fun e => by simpa [v.ordGe_iff_le_ord a0] using e.sub2 h
  have h2 := (v.ordGe_ord_self a).add (h.mono (by omega))
  rw [v.ordGe_iff, not_or] at h1
  rw [v.ordGe_iff_le_ord h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem dominates_aeval_sub_eval {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.OrderGE (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.OrderGE (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.ordGe_zero_algebraMap (p i)))
    have h2 := (v.ordGe_zero_algebraMap (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem derivation_aeval_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ]
theorem exists_place_not_mem (S : Finset (IndexSet k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : IndexSet k Φ) (hWitness : v.OrderGE t 0) => v.exists_const_order_sub_ge_one hWitness
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, hWitness, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [DerivationPlaces.degree_sub_const]; exact_mod_cast (index_weight_pos_of_transcendental ht).ne'))
  have e : consistentBlockSum v t c := v.ordGe_iff.2 (.inr ((t1 v).1 hWitness))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, consistentBlockSum.eq (hr v e.dominatesIterates_map_iff) e⟩)⟩

theorem neg_two_sq_add_one_le_indicator (P : CoordinateFamily k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ ratIndicator k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.exists_transcendental_coord
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, hBNotMem, hINeJ, hThird⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using hThird.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := DerivationPlaces.exists_nonzero_derivation_apply_eq_one hi
  have H0 := (P.homogeneous_aeval_eq_zero_iff P.curveEq_isForm.2).2 dvd_rfl
  have hg := fun l => P.curveEq_isForm.2.pderiv (i := l)
  have r1 := derivation_aeval_eq_sum D P.y P.H
  have r2 := congrArg (aeval P.y) P.curveEq_isForm.2.sum_X_mul_pderiv
  rw [H0, map_zero, hThird, Finset.sum_insert hBNotMem, Finset.sum_pair hINeJ, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have hPartialNeZero : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := exists_pderiv_not_dvd_of_squarefree P.curveEq_prime P.curveEq_prime.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [hThird, Finset.sum_insert hBNotMem, Finset.sum_pair hINeJ] at r2
    refine hl ((P.homogeneous_aeval_eq_zero_iff (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, hMuOrder, hMuSpec⟩ : ∃ μ : IndexSet k P.Φ → ℤ, (∀ v : IndexSet k P.Φ, v.VanishesToOrder P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : IndexSet k P.Φ, v.OrderGE (D (P.y j)) (-μ v) :=
    ⟨fun v => v.ord2 (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.placeOrder3 P.y,
      fun v => (IndexSet.vanishes_iff_zero_or_le_order (hg j)).2 ((v.ordGe_ord_self _).mono (by linarith)),
      fun v => by linarith [(v.ordGe_iff_le_ord hPartialNeZero).1 ((IndexSet.vanishes_iff_zero_or_le_order (hg j)).1 (v.vanishesToOrder_zero _ _))],
      fun v => ((IndexSet.ordGe_mul_iff hPartialNeZero).1 (r1 ▸ ((IndexSet.vanishes_iff_zero_or_le_order (hg i)).1 (v.vanishesToOrder_zero _ _)).neg2)).mono (by linarith)⟩
  have hDominatesImp : ∀ (v : IndexSet k P.Φ) l (c : k), v.OrderGE (D (P.y l)) (-μ v) → v.ord2 (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.ord2 (P.y l - algebraMap k _ c) - μ v ≤ v.derivOrd D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.ord_derivation_of_ord_ne_zero d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.ordGe_iff_le_ord s] at a
    omega
  have hDominatesD : ∀ v : IndexSet k P.Φ, v.OrderGE (D (P.y i)) (-μ v) := fun v => d1 ▸ v.ordGe_zero_one.mono (neg_nonpos.2 (hMuOrder v))
  have nu : ∀ v : IndexSet k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.derivOrd D ∧
      ∀ (A : ArithmeticCompatibleForms k 2) r, A.IsHomogeneous r → v.VanishesToOrder P.y A 1 → v.VanishesToOrder P.y A n := fun v => by
    by_cases e : ∀ l, v.OrderGE (P.y l) 0
    · choose p hp using fun l => v.exists_const_order_sub_ge_one (e l)
      have z : v.placeOrder3 P.y = 0 := IndexSet.minOrd_eq_of_attained (i := P.b) e (by simp [P.one, IndexSet.ordGe_iff])
      have hNeZero62 : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        transcendental_iff_ne_algebra_map.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, hLOrd, l1⟩ := v.exists_coord_attaining_minOrd hNeZero62
      have hOrdLe := (v.ordGe_iff_le_ord hLOrd).1 (hp l)
      refine ⟨_, hDominatesImp v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.order_ge_zero_left _, hDominatesD v, hMuSpec v]
      rw [IndexSet.vanishes_iff_zero_or_le_order hA, z, mul_zero, zero_add] at s ⊢
      have := dominates_aeval_sub_eval (by omega) (fun s => l1 ▸ v.ordGe_minOrd (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [consistentBlockSum.eq (dominates_aeval_sub_eval zero_le_one hp A) (consistentBlockSum_zero_iff.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := hDominatesImp v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.order_ge_zero_left _, hDominatesD v, hMuSpec v])
      rw [dominatesIterates_iff_le_of_nonpos v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 degreeBound4 using nu
  rw [degree_eq_finsum_derivation_order d0, finsum_eq_sum_of_support_subset _ (s := (finite_derivOrd_ne_zero D).toFinset) fun v hWitness => by simpa using hWitness]
  generalize (finite_derivOrd_ne_zero D).toFinset = S
  obtain ⟨O, hO⟩ := exists_place_not_mem S
  have e0 := P.degree_pos4
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v hWitness => ne_of_mem_of_not_mem hWitness hO
  obtain ⟨A, a1, a2, a3⟩ := exists_homogeneous_aeval_ne_zero_vanishesToOrder P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v hWitness => if_neg (ne v hWitness), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := sum_orders_le_degree_mul_height a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v hWitness => by
    have := a3 v hWitness
    split_ifs at this ⊢
    exacts [this, degreeBound4 v A _ a1 this]
  have h2 := sum_orders_le_degree_mul_height (hg j) hPartialNeZero S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v hWitness => if_neg (ne v hWitness), ← P.evalExpand] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.evalExpand] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem exists_weierstrass_equation (hx : MinimalPoleFunction O x) (h2 : O.ord2 x = -2) (hy : weightedSimplex O y) (h3 : O.ord2 y = -3) : ∃ (y : Φ) (p q r : k), weightedSimplex O y ∧
    O.ord2 y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have hNeZero62 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨hEvenPart, hOddPart⟩ := reduce2 (O := O) (a := x ^ 3) (pow_ne_zero 2 hNeZero62) ((O.ordGe_ord_self _).mono (by simp [h2, h3]))
  have c0 : hEvenPart ≠ 0 := fun e => by simp [e, O.ordGe_iff_le_ord (pow_ne_zero 3 x0), h2, h3] at hOddPart
  obtain ⟨widthFactor, hProdOdd⟩ := reduce2 (mul_ne_zero x0 hNeZero62) (hOddPart.mono (by simp [O.order_mul6 x0 hNeZero62, h2, h3]))
  obtain ⟨hSqEven, hSqOdd⟩ := reduce2 (pow_ne_zero 2 x0) (hProdOdd.mono (by simp [O.order_mul6 x0 hNeZero62, h2, h3]))
  obtain ⟨finiteness_branch_of_auxiliary_results, hTwistOdd⟩ := reduce2 hNeZero62 (hSqOdd.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.ratio_scalar_descends (fun v hWitness => ((((hx.reg.pow 3 v hWitness).sub2 ((hy.pow 2 v hWitness).smul hEvenPart)).sub2
    ((hx.reg.mul hy v hWitness).smul widthFactor)).sub2 ((hx.reg.pow 2 v hWitness).smul hSqEven)).sub2 ((hy v hWitness).smul finiteness_branch_of_auxiliary_results))
    ((dominatesIterates_iff_le_of_nonpos O hx.neg.le).1 (hTwistOdd.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq hEvenPart two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨widthFactor, rfl⟩ : ∃ t, widthFactor = 2 * s * t := ⟨widthFactor / (2 * s), by field_simp⟩
  obtain ⟨finiteness_branch_of_auxiliary_results, rfl⟩ : ∃ t, finiteness_branch_of_auxiliary_results = 2 * s * t := ⟨finiteness_branch_of_auxiliary_results / (2 * s), by field_simp⟩
  have s1 : O.ord2 (s • y) = -3 := by rw [Algebra.smul_def, O.order_mul6 ((map_ne_zero _).2 s0) hNeZero62, O.order_algebra_map, h3, zero_add]
  refine ⟨s • y + (widthFactor • x + algebraMap k Φ finiteness_branch_of_auxiliary_results), widthFactor ^ 2 - hSqEven, 2 * widthFactor * finiteness_branch_of_auxiliary_results - α, finiteness_branch_of_auxiliary_results ^ 2 - β,
    fun v hWitness => ((hy v hWitness).smul s).add (hx.reg.affine_transform _ _ v hWitness), (order_add_eq_of_higher_order (smul_ne_zero s0 hNeZero62)
      ((((O.ordGe_ord_self x).mono (by omega)).smul widthFactor).add ((O.ordGe_zero_algebraMap finiteness_branch_of_auxiliary_results).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [OneVariableFunctionField k E]
theorem companion_eq_of_pole_bound (φ : E →ₐ[k] Φ) {P Q : IndexSet k Φ} {h : Φ} {z : E} (hh : MinimalPoleFunction P h) (hz : MinimalPoleFunction (upper_companion φ P) z)
    (le : (upper_companion φ P).ord2 z ≤ P.ord2 h) (e : upper_companion φ O = upper_companion φ P) (h1 : O.OrderGE h 1) (h2 : Q.OrderGE h 1) : upper_companion φ Q = upper_companion φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, hRelBound2⟩ := (minimalPoleFunction_ord_le_and_relation φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : IndexSet k Φ) (γ : ℕ → k), v.OrderGE h 1 →
      consistentBlockSum v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [consistentBlockSum, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact IndexSet.OrderGE.sum2 fun i _ => ((v.ordGe_zero_algebraMap _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have hDominatesSub := fun (v : IndexSet k Φ) (s : v.OrderGE h 1) =>
    r ▸ (consistentBlockSum_zero_iff.2 (v.order_ge_zero_left 1)).sub2 (((consistentBlockSum_zero_iff.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := IndexSet.OrderGE.of_const_mul_error (m := 0) (n := 0) (hDominatesSub O h1).dominatesIterates_map_iff fun t => n ((ev O α h1).eq (consistentBlockSum_zero_iff.2 t))
    rw [ordGe_zero_map_iff, e, dominatesIterates_iff_le_of_nonpos _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (hDominatesSub Q h2).eq (consistentBlockSum_zero_iff.2 ((consistentBlockSum_zero_iff.1 (a0 ▸ ev Q α h2)).mul ((ordGe_zero_map_iff φ Q z).2 (hz.reg _ n))))
  exact hRelBound2 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem exists_doubling_point (hSecondJointNeNegOne : ∀ (O : IndexSet k Φ) a, weightedSimplex O a → O.ord2 a ≠ -1) (hx : MinimalPoleFunction O x) (h2 : O.ord2 x = -2) (hy : weightedSimplex O y)
    (h3 : O.ord2 y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : IndexSet k Φ}
    (ha : consistentBlockSum P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : IndexSet k Φ) (a' : k), MinimalPoleFunction P h ∧
      P.ord2 h = -2 ∧ O.OrderGE h 1 ∧ Q.OrderGE h 1 ∧ consistentBlockSum Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have hNeZero62 : y ≠ 0 := fun e => by simp [e] at h3
  have hPNeO : P ≠ O := fun s => ((dominatesIterates_iff_le_of_nonpos O le_rfl).1 (s ▸ ha.dominatesIterates_map_iff)).not_gt hx.neg
  obtain ⟨b, hb : consistentBlockSum P y b⟩ := P.exists_const_order_sub_ge_one (hy P hPNeO)
  have hCurveEq := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((consistentBlockSum_algebraMap P p).mul (ha.pow 2))).add ((consistentBlockSum_algebraMap P q).mul ha)).add (consistentBlockSum_algebraMap P r))
  have hBNeZero : b ≠ 0 := fun s => c0 (by rw [← hCurveEq, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hBNeZero)⟩
  have hMapEq := congrArg (algebraMap k Φ) hCurveEq
  have hMapL := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at hMapEq hMapL
  obtain ⟨hSubOrd, hSubDom, hSubNeZero⟩ := hx.sub2 a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : weightedSimplex O t := fun v hWitness => ht ▸ (v.ordGe_zero_algebraMap b).add ((v.ordGe_zero_algebraMap l).mul (hSubOrd.reg v hWitness))
  have t2 : O.OrderGE t (O.ord2 y + 1) :=
    ht ▸ ((O.ordGe_zero_algebraMap b).mono (by omega)).add (((O.ordGe_zero_algebraMap l).mul (O.ordGe_ord_self _)).mono (by omega))
  have hTransfer : ∀ v, consistentBlockSum v x a → consistentBlockSum v t b := fun v s => by
    simpa [ht] using (consistentBlockSum_algebraMap v b).add ((consistentBlockSum_algebraMap v l).mul (s.sub2 (consistentBlockSum_algebraMap v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hSubNeZero), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - hMapEq - (x - algebraMap k Φ a) * hMapL
  obtain ⟨u0, u1⟩ := order_add_eq_of_higher_order hNeZero62 t2
  obtain ⟨hSumNeg, hSumNegSpec⟩ := order_add_eq_of_higher_order hNeZero62 t2.neg2
  rw [← sub_eq_add_neg] at hSumNeg hSumNegSpec
  have hOrdSq := fun v : IndexSet k Φ => v.order_div2 u0 (pow_ne_zero 2 hSubNeZero)
  simp only [IndexSet.order_pow_mul, Nat.cast_ofNat] at hOrdSq
  have h0 := div_ne_zero u0 (pow_ne_zero 2 hSubNeZero)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id hOrdSq h0
  have hOrdNonneg : ∀ v, v ≠ O → 0 ≤ v.ord2 (y - t) + v.ord2 h := fun v hWitness => by
    rw [← v.order_mul6 hSumNeg h0, id]
    exact (dominatesIterates_iff_le_of_nonpos v le_rfl).1 ((hx.sub2 _).1.reg v hWitness)
  have hSubDom2 := fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).1 ((hy v hWitness).sub2 (t1 v hWitness))
  have hAddDom := fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).1 ((hy v hWitness).add (t1 v hWitness))
  have hDoubleIff := ((hb.add (hTransfer P ha)).scaleParameter (add_self_eq_zero.not.2 hBNeZero)).2
  obtain ⟨R, hRNeO, hR⟩ : ∃ R, R ≠ O ∧ R.ord2 (y - t) < R.ord2 (x - algebraMap k Φ a) := by_contra fun n =>
    hSecondJointNeNegOne O ((y - t) / (x - algebraMap k Φ a)) (fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).2 (by
      rw [v.order_div2 hSumNeg hSubNeZero, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, hWitness, s⟩)) (by rw [O.order_div2 hSumNeg hSubNeZero]; omega)
  have hRFact := hSubDom2 R hRNeO
  have hPOrd := (P.ordGe_iff_le_ord hSubNeZero).1 ha
  have hPNeR : P ≠ R := fun s => by
    have := hOrdNonneg P hPNeO
    rw [hOrdSq, hDoubleIff, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := exists_zero_places_sum_eq_degree (k := k) (x - algebraMap k Φ a)
  rw [hSubOrd.reg.compatible_pairing_sum_formula, hSubDom, h2] at s2
  have hSumLeTwo : ∀ U ⊆ T, ∑ v ∈ U, v.ord2 (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v hWitness _ => ((s1 v).1 hWitness).le).trans s2.le
  have hPairSubset : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 hPOrd) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have hPairSum := hSumLeTwo _ hPairSubset
  rw [Finset.sum_pair hPNeR] at hPairSum
  have hP : P.ord2 h = -2 := by rw [hOrdSq]; omega
  have hO : O.ord2 h = 1 := by rw [hOrdSq]; omega
  have hHDominated : weightedSimplex P h := fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).2 (by
    by_cases hVEqO : v = O
    · rw [hVEqO]; omega
    by_cases hVEqR : v = R
    · have := hOrdNonneg R hRNeO
      rw [hVEqR]; omega
    have a1 := hAddDom v hVEqO
    by_cases hVMemT : v ∈ T
    · have a2 := hSumLeTwo _ (Finset.insert_subset hVMemT hPairSubset)
      rw [Finset.sum_insert (by simp [hWitness, hVEqR]), Finset.sum_pair hPNeR] at a2
      rw [s1] at hVMemT
      omega
    · rw [s1] at hVMemT
      rw [hOrdSq]; omega)
  obtain ⟨U, hUMem, hUSum⟩ := exists_zero_places_sum_eq_degree (k := k) h
  rw [hHDominated.compatible_pairing_sum_formula, hP, ← Finset.add_sum_erase _ _ ((hUMem O).2 (by omega)), hO] at hUSum
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.ord2 h) (by omega)
  obtain ⟨hQNeO, hQ⟩ := Finset.mem_erase.1 hQ
  have hQDominates : Q.OrderGE h 1 := (Q.ordGe_iff_le_ord h0).2 ((hUMem Q).1 hQ)
  exact ⟨h, Q, _, ⟨hHDominated, by omega, fun a s s' => by have := hSecondJointNeNegOne P a s; omega⟩, hP, (O.ordGe_iff_le_ord h0).2 hO.ge, hQDominates,
    show Q.OrderGE _ 1 from id ▸ ((hy Q hQNeO).sub2 (t1 Q hQNeO)).mul hQDominates, by rw [← hCurveEq, ← hl]; ring⟩

end
end SupplementaryConditions.C
