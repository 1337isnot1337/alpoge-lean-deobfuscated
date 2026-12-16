/- Reading edition
Uses independent powers of a transcendental function and rank estimates for adding
effective divisors to obtain a lower bound for spaces of functions with prescribed poles.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs
set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.DivisorRankLowerBound
open IntermediateField ArithmeticBackground
variable {k E : Type} [Field k] [Field E] [Algebra k E]
def divisorSpace (A : IndexSet k E → ℤ) : Submodule k E where
  carrier := {f | ∀ v : IndexSet k E, v.OrderGE f (-A v)}
  add_mem' a b v := (a v).add (b v)
  zero_mem' v := v.ordGe_iff.2 (.inl rfl)
  smul_mem' c _ h v := (h v).smul c
def divisorRank (A : IndexSet k E → ℤ) : Cardinal := Module.rank k (divisorSpace A)
theorem degree_eq_sum_of_support_subset (D : IndexSet k E →₀ ℕ) {S : Finset (IndexSet k E)} (h : D.support ⊆ S) : (D.degree : ℤ) = ∑ v ∈ S, (D v : ℤ) := by
  rw [← Nat.cast_sum]
  exact congrArg _ (Finset.sum_subset h fun v _ n => Finsupp.notMem_support_iff.1 n)
theorem linear_independent_pow_mul {t : E} (ht : Transcendental k t) {ι : Type} {ω : ι → E} (h : LinearIndependent k⟮t⟯ ω) : LinearIndependent k fun p : ℕ × ι => t ^ p.1 * ω p.2 := by
  have a := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))
  have b : LinearIndependent k fun i : ℕ => AdjoinSimple.gen k t ^ i := .of_comp k⟮t⟯.val.toLinearMap (by convert a using 1; ext i; simp)
  exact linearIndependent_smul b h
theorem sigma_index_pair_injective {n : ℕ} (a : Fin n → ℕ) : Function.Injective fun s : Σ j : Fin n, Fin (a j) => ((s.2.1, s.1) : ℕ × Fin n) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  rw [show i = j from Fin.ext e1]
theorem scale2 {t ω : E} {d r e : ℕ} (l : HasPoleBound k t ω d) (a : e + d ≤ r) (v : IndexSet k E) : v.OrderGE (t ^ e * ω) (-(r * max (-v.ord2 t) 0)) := by
  refine ((((v.ordGe_ord_self t).mono (min_le_left _ 0)).pow e).mul (l v)).mono ?_
  generalize v.ord2 t = o
  rw [show max (-o) 0 = -min o 0 by omega, mul_neg, neg_neg, ← add_mul]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast a) (min_le_right _ _)
theorem sum_le_divisor_rank_of_pole_bounds {t : E} (ht : Transcendental k t) {n : ℕ} {ω : Fin n → E} {d a : Fin n → ℕ} (h : LinearIndependent k⟮t⟯ ω) (l : ∀ j, HasPoleBound k t (ω j) (d j)) {r : ℕ}
    (hr : ∀ j, a j + d j ≤ r + 1) : ((∑ j, a j : ℕ) : Cardinal) ≤ divisorRank fun v : IndexSet k E => r * max (-v.ord2 t) 0 := by
  have i := (linear_independent_pow_mul ht h).comp _ (sigma_index_pair_injective a)
  have c : Cardinal.mk (Σ j : Fin n, Fin (a j)) = (∑ j, a j : ℕ) := by
    rw [Cardinal.mk_fintype, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have q : ∀ s : Σ j : Fin n, Fin (a j), s.2.1 + d s.1 ≤ r := fun s => Nat.lt_succ_iff.1 ((Nat.add_lt_add_right s.2.2 _).trans_le (hr s.1))
  exact (c.symm.trans ((Cardinal.mk_range_eq _ i.injective).symm.trans (rank_span i).symm)).trans_le
    (Submodule.rank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun s => scale2 (l s.1) (q s))))
variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k E]
theorem divisorRank_le_add_one_of_eq_add_one (A A' : IndexSet k E → ℤ) (w : IndexSet k E) (h : ∀ v ≠ w, A' v = A v) (e : A' w = A w + 1) : divisorRank A' ≤ divisorRank A + 1 := by
  by_cases c : divisorSpace A' ≤ divisorSpace A
  · exact (Submodule.rank_mono c).trans le_self_add
  obtain ⟨g, g1, g2⟩ := SetLike.not_le_iff_exists.1 c
  have low : ∀ f ∈ divisorSpace A', w.OrderGE f (-A w) → f ∈ divisorSpace A := fun f a b v => by
    by_cases q : v = w
    · exact q ▸ b
    · exact h v q ▸ a v
  have n : ¬ w.OrderGE g (-A' w + 1) := fun b => g2 (low g g1 (b.mono (by omega)))
  have hgNeZero : g ≠ 0 := fun z => g2 (z ▸ zero_mem _)
  have le : divisorSpace A' ≤ divisorSpace A ⊔ Submodule.span k {g} := fun f a => by
    have u : w.OrderGE (f / g) 0 := IndexSet.OrderGE.of_const_mul_error (u := g) (m := -A' w) (by rw [mul_div_cancel₀ _ hgNeZero, add_zero]; exact a w) n
    obtain ⟨c, hc⟩ := w.exists_const_order_sub_ge_one u
    have b := (g1 w).mul hc
    rw [mul_sub, mul_div_cancel₀ _ hgNeZero, mul_comm, ← Algebra.smul_def] at b
    exact Submodule.mem_sup.2 ⟨f - c • g, low _ (sub_mem a (Submodule.smul_mem _ c g1)) (b.mono (by omega)), c • g,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g), sub_add_cancel _ _⟩
  exact (Submodule.rank_mono le).trans ((Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add le_rfl ((rank_span_le _).trans_eq (Cardinal.mk_singleton g))))
theorem divisor_rank_add_le_rank_add_degree (B : IndexSet k E →₀ ℕ) : ∀ A : IndexSet k E → ℤ, divisorRank (fun v => A v + B v) ≤ divisorRank A + (B.degree : ℕ) := by
  classical
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B C hB hC =>
    intro A
    rw [show (fun v => A v + (B + C) v) = fun v => (A v + B v) + C v from funext fun v => by simp [add_assoc], map_add, Nat.cast_add, ← add_assoc]
    exact (hC _).trans (add_le_add (hB A) le_rfl)
  | single w n =>
    intro A
    rw [Finsupp.degree_single]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (divisorRank_le_add_one_of_eq_add_one _ _ w (fun v q => by simp [q.symm]) (by simp [add_assoc])).trans (add_le_add ih le_rfl)
theorem exists_nonzero_vanishing_away_from_poles {t : E} (ht : Transcendental k t) (D : IndexSet k E →₀ ℕ) : ∃ h : E, h ≠ 0 ∧ ∀ v : IndexSet k E, v.OrderGE t 0 → v.OrderGE h (D v) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, fun v _ => v.ordGe_zero_one⟩
  | add B C hB hC =>
    obtain ⟨a, a0, ha⟩ := hB
    obtain ⟨b, hbNeZero, hb⟩ := hC
    exact ⟨a * b, mul_ne_zero a0 hbNeZero, fun v q => ((ha v q).mul (hb v q)).mono (by simp)⟩
  | single w n =>
    by_cases q : w.OrderGE t 0
    · obtain ⟨c, hc⟩ := w.exists_const_order_sub_ge_one q
      refine ⟨(t - algebraMap k E c) ^ n, pow_ne_zero _ (sub_ne_zero.2 (ArithmeticBackground.transcendental_iff_ne_algebra_map.1 ht c)), fun v u => ?_⟩
      by_cases e : w = v
      · subst e
        exact (hc.pow n).mono (by simp)
      · exact ((u.sub2 (v.ordGe_zero_algebraMap c)).pow n).mono (by simp [e])
    · exact ⟨1, one_ne_zero, fun v u => v.ordGe_zero_one.mono (by rw [Finsupp.single_eq_of_ne fun e : v = w => q (e ▸ u)]; rfl)⟩
theorem divisor_lower_bound_of_pole_basis : PartialHomomorphisms.DivisorLowerBoundFromPoleBasis := by
  intro k E _ _ _ _ _ _ t ht ω d li l D
  classical
  obtain ⟨h, h0, hh⟩ := exists_nonzero_vanishing_away_from_poles ht D
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (IndexSet k E), D.support ⊆ S ∧ ∀ v ∉ S, v.ord2 t = 0 ∧ v.ord2 h = 0 :=
    ⟨D.support ∪ ((finite_ord_ne_zero t).union (finite_ord_ne_zero h)).toFinset, Finset.subset_union_left, fun v n => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at n
      exact n.2⟩
  have fs : ∀ f : IndexSet k E → ℤ, (∀ v ∉ S, f v = 0) → ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f z =>
    finsum_eq_sum_of_support_subset f fun v hvSupport => by_contra fun n => hvSupport (z v n)
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ, (∀ j, d j ≤ r) ∧ ∀ v ∈ S, (D v - v.ord2 h).toNat ≤ r :=
    ((Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (d j)).and
      ((Filter.eventually_all_finset S).2 fun v _ => Filter.eventually_ge_atTop _)).exists
  have le : ∀ v : IndexSet k E, D v - v.ord2 h ≤ r * max (-v.ord2 t) 0 := fun v => by
    by_cases q : 0 ≤ v.ord2 t
    · have := (v.ordGe_iff_le_ord h0).1 (hh v (v.ordGe_iff.2 (.inr q)))
      exact (sub_nonpos.2 this).trans (mul_nonneg (Int.natCast_nonneg r) (le_max_right _ _))
    · have := r2 v (by_contra fun n => q (s2 v n).1.ge)
      exact (Int.toNat_le.1 this).trans (le_mul_of_one_le_right (Int.natCast_nonneg r) (by omega))
  obtain ⟨B, hSupportSub, hDivisorEq⟩ : ∃ B : IndexSet k E →₀ ℕ, B.support ⊆ S ∧ ∀ v, D v - v.ord2 h + B v = r * max (-v.ord2 t) 0 :=
    ⟨.onFinset S (fun v => (r * max (-v.ord2 t) 0 - (D v - v.ord2 h)).toNat) fun v n => by_contra fun z => n (by
        simp [s2 v z]), Finsupp.support_onFinset_subset, fun v => by
      rw [Finsupp.onFinset_apply, Int.toNat_of_nonneg (sub_nonneg.2 (le v)), add_sub_cancel]⟩
  have e : D.degree + B.degree = r * indexWeight k t := by
    have a := Finset.sum_congr rfl fun v (_ : v ∈ S) => hDivisorEq v
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← degree_eq_sum_of_support_subset D s1, ← degree_eq_sum_of_support_subset B hSupportSub, ← fs _ fun v n => (s2 v n).2, finsum_ord_eq_zero,
      ← fs (fun v => max (-v.ord2 t) 0) fun v n => by simp [(s2 v n).1], finsum_neg_part_ord_eq_degree, sub_zero] at a
    exact_mod_cast a
  have c : ∑ j, (r - d j + 1) + ∑ j, d j = r * indexWeight k t + indexWeight k t := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => show r - d j + 1 + d j = r + 1 by have := r1 j; omega]
    simp [mul_add, mul_comm]
  have m := divisor_rank_add_le_rank_add_degree B fun v => D v - v.ord2 h
  rw [funext hDivisorEq] at m
  have w : ((D.degree + indexWeight k t - ∑ j, d j : ℕ) : Cardinal) ≤ divisorRank fun v => D v - v.ord2 h := by
    by_cases q : ∑ j, d j ≤ D.degree + indexWeight k t
    · refine (Cardinal.add_nat_le_add_nat_iff B.degree).1 (le_trans ?_ ((sum_le_divisor_rank_of_pole_bounds (a := fun j => r - d j + 1) ht li l fun j => by have := r1 j; omega).trans m))
      rw [← Nat.cast_add, Nat.cast_le]
      omega
    · rw [Nat.sub_eq_zero_of_le (not_le.1 q).le, Nat.cast_zero]
      exact zero_le
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank w
  refine ⟨fun i => h⁻¹ * (f i).1, hf.map' (LinearMap.mulLeft k h⁻¹ ∘ₗ (divisorSpace _).subtype) (LinearMap.ker_eq_bot.2
    ((mul_right_injective₀ (inv_ne_zero h0)).comp Subtype.val_injective)), fun i v => ?_⟩
  refine IndexSet.OrderGE.of_const_mul_error (u := h) (m := v.ord2 h) ?_ (by rw [v.ordGe_iff_le_ord h0]; omega)
  rw [mul_inv_cancel_left₀ h0]
  exact ((f i).2 v).mono (by beta_reduce; omega)
end PartialHomomorphisms.DivisorRankLowerBound
