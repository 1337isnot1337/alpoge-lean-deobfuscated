/- Reading edition
Defines linear-growth function algebras and power spans, bounds ranks of products, and
studies the squarefree radical of a complex polynomial with Sylvester-style coefficient
rows for families of polynomials.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A.AuxiliaryBounds
open Polynomial Metric Matrix
section
variable {R : Type} [CommRing R] [Algebra ℂ R] {V : Submodule ℂ R} {C : ℕ}
def Filtration2 (V : Submodule ℂ R) (C : ℕ) : Prop := 1 ∈ V ∧ ∀ k : ℕ, Module.rank ℂ ↥(V ^ k) ≤ (C * (k + 1) : ℕ)
def powerSpan2 (f : R) (d : ℕ) : Submodule ℂ R := .span ℂ (Set.range fun i : Fin d => f ^ i.1)
theorem tensorPow_mem (f : R) {d i : ℕ} (h : i < d) : f ^ i ∈ powerSpan2 f d := Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
theorem one_mem_powerSpan (f : R) {d : ℕ} (h : 0 < d) : 1 ∈ powerSpan2 f d := by simpa using tensorPow_mem f h
theorem rank_powerSpan_le (f : R) (d : ℕ) : Module.rank ℂ (powerSpan2 f d) ≤ d :=
  (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin d))
theorem compose (U W : Submodule ℂ R) : Module.rank ℂ ↥(U * W) ≤ Module.rank ℂ U * Module.rank ℂ W := by
  rw [← Submodule.mulMap_range, ← rank_tensorProduct']; exact rank_range_le _
theorem linear_growth_powerSpan_two (s : R) : Filtration2 (powerSpan2 s 2) 1 := by
  refine ⟨one_mem_powerSpan s two_pos, fun k => (Submodule.rank_mono (t := powerSpan2 s (k + 1)) ?_).trans (by rw [one_mul]; exact rank_powerSpan_le s _)⟩
  induction k with
  | zero => exact (pow_zero _).trans_le (Submodule.one_le.2 (one_mem_powerSpan s one_pos))
  | succ k ih =>
    refine (pow_succ _ k).trans_le ((mul_le_mul' ih le_rfl).trans ((Submodule.span_mul_span ℂ _ _).trans_le (Submodule.span_le.2 ?_)))
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (pow_add s i j).symm (tensorPow_mem s (by omega))
theorem Filtration2.mono (h : Filtration2 V C) {C' : ℕ} (c : C ≤ C') : Filtration2 V C' :=
  ⟨h.1, fun k => (h.2 k).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ c))⟩
theorem Filtration2.scale2 (h : Filtration2 V C) {a b : ℕ} (c : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (Submodule.one_le.2 h.1) c
theorem Filtration2.ev (h : Filtration2 V C) {σ : Type} {y : σ → R} (m : ∀ i, y i ∈ V) {p : MvPolynomial σ ℂ} {N : ℕ} (d : p.totalDegree ≤ N) :
    MvPolynomial.aeval y p ∈ V ^ N := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun μ k => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (h.scale2 ((MvPolynomial.le_totalDegree k).trans d) ?_)
  rw [Finsupp.sum]
  induction μ.support using Finset.induction_on with
  | empty => exact Submodule.one_le.1 (pow_zero V).ge
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (m i) _) ih
theorem Filtration2.sup_of_integral_relation [Nontrivial R] (h : Filtration2 V C) {f : R} {a : ℕ → R} {N d : ℕ} (m : ∀ i, a i ∈ V ^ N) (u : IsUnit (a d))
    (e : ∑ i ∈ Finset.range (d + 1), a i * f ^ i = 0) : Filtration2 (V ⊔ ℂ ∙ f) (C * (N + 1) * d) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero fun z => u.ne_zero (by simpa [z] using e)
  have m' := fun i {j} (t : j < d) => Submodule.mul_mem_mul (h.scale2 N.le_succ (m i)) (tensorPow_mem f t)
  have s : (ℂ ∙ a d) * (V ⊔ ℂ ∙ f) * powerSpan2 f d ≤ V ^ (N + 1) * powerSpan2 f d := by
    rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.span_mul_span]
    refine sup_le (mul_le_mul' ((mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 (m d)) le_rfl).trans (pow_succ V N).ge) le_rfl)
      ((Submodule.span_mul_span ℂ _ _).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨_, ⟨_, rfl, f, rfl, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (show _ = a d * f ^ (i.1 + 1) by ring) ?_
    rcases (Nat.succ_le_of_lt i.2).eq_or_lt with t | t
    · rw [show i.1 + 1 = d from t, eq_neg_of_add_eq_zero_right ((Finset.sum_range_succ _ d).symm.trans e)]
      exact neg_mem (sum_mem fun j k => m' j (Finset.mem_range.1 k))
    · exact m' d t
  refine ⟨Submodule.mem_sup_left h.1, fun k => ?_⟩
  have s' : ((ℂ ∙ a d) * (V ⊔ ℂ ∙ f)) ^ k * powerSpan2 f d ≤ (V ^ (N + 1)) ^ k * powerSpan2 f d := by
    generalize (ℂ ∙ a d) * (V ⊔ ℂ ∙ f) = A, V ^ (N + 1) = W at s
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul' le_rfl s).trans ((mul_left_comm _ _ _).trans_le (mul_le_mul' le_rfl ih))
  rw [mul_pow, ← pow_mul] at s'
  refine (LinearMap.rank_le_of_injective ((LinearMap.mulLeft ℂ (a d ^ k)).restrict fun x t => s' (Set.mem_of_eq_of_mem (mul_one _).symm
    (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) k) t) (one_mem_powerSpan f d0))))
    fun x y t => Subtype.ext ((u.pow k).mul_left_cancel (congrArg Subtype.val t))).trans ((compose _ _).trans
    ((mul_le_mul' (h.2 _) (rank_powerSpan_le f d)).trans ?_))
  rw [← Nat.cast_mul, Nat.cast_le, mul_right_comm _ d, mul_assoc C (N + 1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
end

abbrev mappedD : Set ℂ := ball 0 1
theorem indicator2 {h : ℂ → ℂ} (d : DifferentiableOn ℂ h mappedD) (z : ¬ ∀ s ∈ mappedD, h s = 0) {n : ℕ} {t : Fin n → ℂ} (i : Function.Injective t)
    (r : ∀ j, t j ∈ mappedD ∧ h (t j) = 0) (m : ℕ) (c : Fin m → Fin n → ℂ)
    (e : ∀ s ∈ mappedD, ∑ b : Fin m, (∑ a : Fin n, s ^ a.1 * c b a) * h s ^ b.1 = 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have c0 : c 0 = 0 := eq_zero_of_forall_index_sum_pow_mul_eq_zero i fun j => by
      simpa [Fin.sum_univ_succ, (r j).2] using e _ (r j).1
    refine funext (Fin.cases c0 (congrFun (ih (fun b => c b.succ) (((d.analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero
      (DifferentiableOn.analyticOnNhd (by fun_prop) isOpen_ball) (fun s k => ?_) (convex_ball _ _).isPreconnected).resolve_left z))))
    rw [← e s k, Fin.sum_univ_succ, c0, Finset.mul_sum]
    simp [pow_succ', mul_left_comm]
theorem val {V : Submodule ℂ (mappedD → ℂ)} {C : ℕ} (h : Filtration2 V C) (hs : Subtype.val ∈ V) {G : ℂ → ℂ} (m : (fun s : mappedD => G s) ∈ V)
    (d : DifferentiableOn ℂ G mappedD) (v : ℂ) : (∀ s ∈ mappedD, G s = v) ∨ {s ∈ mappedD | G s = v}.encard ≤ (2 * C + 1 : ℕ) := by
  refine or_iff_not_imp_left.2 fun z => not_lt.1 fun k => ?_
  obtain ⟨t, t1, t2⟩ := (Set.finite_univ (α := Fin (2 * C + 1 + 1))).exists_injOn_of_encard_le (t := {s ∈ mappedD | G s = v}) (by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_succ]; exact Order.add_one_le_of_lt k)
  generalize hn : 2 * C + 1 + 1 = n at t t1 t2
  have m' : ∀ p : Fin n × Fin n, Subtype.val ^ p.2.1 * ((fun s : mappedD => G s) - v • 1) ^ p.1.1 ∈ V ^ (n + n) := fun p => by
    rw [pow_add]
    exact Submodule.mul_mem_mul (h.scale2 p.2.2.le (Submodule.pow_mem_pow _ hs _))
      (h.scale2 p.1.2.le (Submodule.pow_mem_pow _ (sub_mem m (V.smul_mem v h.1)) _))
  have := (LinearIndependent.of_comp (v := fun p => (⟨_, m' p⟩ : ↥(V ^ (n + n)))) (Submodule.subtype _) (Fintype.linearIndependent_iff.2
    fun c e p => congrFun₂ (indicator2 (d.sub_const v) (fun k => z fun s a => sub_eq_zero.1 (k s a)) (Set.injOn_univ.1 t2) (fun j =>
      ⟨(t1 trivial).1, sub_eq_zero.2 (t1 trivial).2⟩) n (fun b a => c (b, a)) fun s k => by
      simpa [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using congrFun e ⟨s, k⟩) p.1 p.2)).cardinal_le_rank.trans (h.2 _)
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fin] at this
  subst hn
  nlinarith
def LogDerivBound (c : ℝ) : Prop := ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (ball 0 r) → (∀ s ∈ ball (0 : ℂ) r, g s ≠ 0) →
  (∀ v, {s ∈ ball (0 : ℂ) r | g s = v}.encard ≤ n) → r * ‖deriv g 0 / g 0‖ ≤ c * n
theorem norm_sub_le_of_log_deriv_bound {c : ℝ} (L : LogDerivBound c) {G : ℂ → ℂ} {n : ℕ} {ε : ℂ} (d : DifferentiableOn ℂ G mappedD) (z : ∀ s ∈ mappedD, G s ≠ 0)
    (v : ∀ v, (∀ s ∈ mappedD, G s = v) ∨ {s ∈ mappedD | G s = v}.encard ≤ n) (k : ‖ε‖ ≤ 1 / 2) (c0 : 0 ≤ c) (k' : c * n * ‖ε‖ ≤ 1 / 10) :
    ‖G ε - G 0‖ ≤ ‖G 0‖ / 4 := by
  have s : closedBall 0 ‖ε‖ ⊆ mappedD := closedBall_subset_ball (by linarith)
  have m0 := mem_closedBall_self (x := (0 : ℂ)) (norm_nonneg ε)
  have m1 := mem_closedBall_zero_iff.2 (le_refl ‖ε‖)
  by_cases hK6 : ∃ v, ∀ s ∈ mappedD, G s = v
  · obtain ⟨v, e⟩ := hK6
    rw [e _ (s m1), e _ (s m0), sub_self, norm_zero]; positivity
  obtain ⟨u, u1, hMax9⟩ := (isCompact_closedBall 0 ‖ε‖).exists_isMaxOn ⟨0, m0⟩ (d.continuousOn.mono s).norm
  have b : ∀ y ∈ closedBall 0 ‖ε‖, ‖G y - G 0‖ ≤ ‖G u‖ / 5 := fun y m => ((convex_closedBall 0 ‖ε‖).norm_image_sub_le_of_norm_deriv_le
    (C := 2 * (c * n) * ‖G u‖) (fun x a => d.differentiableAt (isOpen_ball.mem_nhds (s a))) (fun x a => by
      have t : Set.MapsTo (· + x) (ball 0 (1 / 2)) mappedD := fun y f => mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by
        linarith [mem_ball_zero_iff.1 f, mem_closedBall_zero_iff.1 a]))
      have := L (fun y => G (y + x)) (1 / 2) n one_half_pos (d.comp (by fun_prop) t) (fun y f => z _ (t f)) fun w =>
        (Set.encard_le_encard_of_injOn (f := (· + x)) (t := {s ∈ mappedD | G s = w}) (fun y f => ⟨t f.1, f.2⟩) (add_left_injective x).injOn).trans
          ((v w).resolve_left fun f => hK6 ⟨w, f⟩)
      rw [deriv_comp_add_const, zero_add, norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 (z x (s a)))] at this
      have := mul_le_mul_of_nonneg_left (show ‖G x‖ ≤ ‖G u‖ from hMax9 a) (show 0 ≤ c * n by positivity)
      linarith) m0 m).trans (by
      have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 m) (show 0 ≤ c * n by positivity)).trans k')
        (norm_nonneg (G u))
      rw [sub_zero]; linarith)
  linarith [b ε m1, b u u1, norm_sub_norm_le (G u) (G 0)]

theorem exists_det_ne_zero_submatrix {ι κ : Type} [Fintype κ] [DecidableEq κ] (a : ι → κ → ℂ) (h : ∀ z, (∀ i, a i ⬝ᵥ z = 0) → z = 0) :
    ∃ I : κ → ι, (of fun p => a (I p)).det ≠ 0 := by
  obtain ⟨κ', f, -, s, l⟩ := exists_linearIndependent' ℂ a
  have t : ⊤ ≤ Submodule.span ℂ (Set.range (a ∘ f)) := top_le_iff.2 (s.trans (by_contra fun z => by
    obtain ⟨φ, hPhiNeZero, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 z)
    refine hPhiNeZero ((Pi.basisFun ℂ κ).ext (congrFun (h (fun j => φ (Pi.basisFun ℂ κ j)) fun i => ?_)))
    rw [← show φ (a i) = 0 from k (Submodule.subset_span ⟨i, rfl⟩), ← congrArg φ ((Pi.basisFun ℂ κ).sum_repr (a i)), map_sum]
    simp [dotProduct]))
  let e := (Pi.basisFun ℂ κ).indexEquiv (.mk l t)
  exact ⟨f ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp e e.injective))).ne_zero⟩
def radical4 (g : ℂ[X]) : ℂ[X] := ∏ r ∈ g.roots.toFinset, (X - C r)
section
variable {g : ℂ[X]}
theorem radical_monic : (radical4 g).Monic := monic_prod_X_sub_C _ _
theorem radical_natDegree : (radical4 g).natDegree = g.roots.toFinset.card := natDegree_finsetProd_X_sub_C_eq_card _ _
theorem radical_derivative_ne_zero {v : ℂ} (e : (radical4 g).eval v = 0) : (radical4 g).derivative.eval v ≠ 0 :=
  (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id).eval₂_derivative_ne_zero (.id ℂ) e
variable (hgNe3 : g ≠ 0)
include hgNe3
theorem radical_eval_eq_zero_iff {v : ℂ} : (radical4 g).eval v = 0 ↔ g.eval v = 0 := by
  simp [radical4, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hgNe3]
variable (z : g.eval 0 = 0)
include z
theorem natDegree_pos_of_root3 : 0 < g.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hgNe3 z)
theorem derivative_ne_zero2 : g.derivative ≠ 0 := fun e => (natDegree_pos_of_root3 hgNe3 z).ne' (derivative_eq_zero.1 e)
theorem radical_mul_derivative : ∃ u, radical4 g * g.derivative = g * u ∧ u.natDegree < (radical4 g).natDegree := by
  have n := mul_ne_zero (radical_monic (g := g)).ne_zero (derivative_ne_zero2 hgNe3 z)
  obtain ⟨u, e⟩ := (IsAlgClosed.dvd_iff_roots_le_roots hgNe3 n).2 (Multiset.le_iff_count.2 fun r => by
    rw [count_roots, count_roots, rootMultiplicity_mul n]
    by_cases k : g.IsRoot r
    · have := (rootMultiplicity_pos radical_monic.ne_zero).2 ((radical_eval_eq_zero_iff hgNe3).2 k)
      rw [derivative_rootMultiplicity_of_root k]; omega
    · rw [rootMultiplicity_eq_zero k]; omega)
  have := congrArg natDegree e
  rw [natDegree_mul radical_monic.ne_zero (derivative_ne_zero2 hgNe3 z), natDegree_mul hgNe3 (right_ne_zero_of_mul (e ▸ n))] at this
  exact ⟨u, e, by have := natDegree_derivative_lt (natDegree_pos_of_root3 hgNe3 z).ne'; omega⟩
theorem eq_zero_of_bezout_low_degree {U W : ℂ[X]} (e : U * g + W * g.derivative = 0) (d : W.degree < (radical4 g).natDegree) : U = 0 ∧ W = 0 := by
  obtain rfl : W = 0 := by_contra fun w => w (eq_zero_of_degree_lt_of_eval_finset_eq_zero _ (radical_natDegree ▸ d) fun r k => by_contra fun t => by
    have k := isRoot_of_mem_roots (Multiset.mem_toFinset.1 k)
    have n := mul_ne_zero w (derivative_ne_zero2 hgNe3 z)
    have a := (le_rootMultiplicity_iff n).2 ((pow_rootMultiplicity_dvd g r).trans ⟨-U, by linear_combination e⟩)
    have := (rootMultiplicity_pos hgNe3).2 k
    rw [rootMultiplicity_mul n, rootMultiplicity_eq_zero t, derivative_rootMultiplicity_of_root k] at a; omega)
  exact ⟨by simpa [hgNe3] using e, rfl⟩
end
def sylvesterCoeffs {A : Type} [CommRing A] (F : A[X]) (m : ℕ) (i : ℕ) : Fin m ⊕ Fin m → A :=
  Sum.elim (fun k => (X ^ k.1 * F).coeff i) fun k => (X ^ k.1 * F.derivative).coeff i
theorem sylvester_row_dot (g : ℂ[X]) {m : ℕ} (i : ℕ) (u w : Fin m → ℂ) :
    sylvesterCoeffs g m i ⬝ᵥ Sum.elim u w = (ofFn m u * g + ofFn m w * g.derivative).coeff i := by
  simp only [sylvesterCoeffs, sumElim_dotProduct_sumElim]
  simp only [dotProduct, ofFn_eq_sum_monomial, Finset.sum_mul, coeff_add, finsetSum_coeff, ← C_mul_X_pow_eq_monomial, mul_assoc,
    coeff_C_mul, mul_comm (u _), mul_comm (w _)]
theorem ofFn_coeff_eq_sub_leading {w : ℂ[X]} {m : ℕ} (d : w.natDegree ≤ m) : ofFn m (fun k => w.coeff k) = w - C (w.coeff m) * X ^ m := by
  rw [eq_sub_iff_add_eq, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial, ← Finset.sum_range fun k => monomial k (w.coeff k),
    ← Finset.sum_range_succ fun k => monomial k (w.coeff k), ← as_sum_range' w _ (Nat.lt_succ_of_le d)]
abbrev ev {σ : Type} (y : σ → ℂ) := MvPolynomial.eval y
def RadicalCoeffsUniform {σ : Type} (F : (MvPolynomial σ ℂ)[X]) (D : MvPolynomial σ ℂ) (m : ℕ) : Prop := ∀ k, ∃ ω, ∀ y,
  ev y (F.leadingCoeff * D) ≠ 0 → (radical4 (F.map (ev y))).natDegree = m ∧ ev y D * (radical4 (F.map (ev y))).coeff k = ev y ω
theorem map_eval_ne_zero2 {σ : Type} {F : (MvPolynomial σ ℂ)[X]} {y : σ → ℂ} (h : ev y F.leadingCoeff ≠ 0) : F.map (ev y) ≠ 0 :=
  fun z => h ((coeff_map _ _).symm.trans (by rw [z, coeff_zero]))
theorem curve_valuation_ratio_cases {σ : Type} {F : (MvPolynomial σ ℂ)[X]} (hFirstFamily : F ≠ 0) (z : ∀ y, (F.map (ev y)).eval 0 = 0) :
    ∃ m ≤ F.natDegree, ∃ I : Fin m ⊕ Fin m → ℕ, F.leadingCoeff * (of fun p => sylvesterCoeffs F m (I p)).det ≠ 0 ∧
      RadicalCoeffsUniform F (of fun p => sylvesterCoeffs F m (I p)).det m := by
  have le : ∀ y, (radical4 (F.map (ev y))).natDegree ≤ F.natDegree := fun y => radical_natDegree.trans_le ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le))
  obtain ⟨y₁, h₁⟩ := not_forall.1 (mt MvPolynomial.funext (leadingCoeff_ne_zero.2 hFirstFamily))
  obtain ⟨m, ⟨y₀, h₀, hm⟩, hMaxDegree⟩ := Set.exists_max_image ((fun y => (radical4 (F.map (ev y))).natDegree) '' {y | ev y F.leadingCoeff ≠ 0}) id
    ((Set.finite_le_nat _).subset (Set.forall_mem_image.2 fun y _ => le y)) ⟨_, y₁, by simpa using h₁, rfl⟩
  obtain ⟨I, hI⟩ := exists_det_ne_zero_submatrix (sylvesterCoeffs (F.map (ev y₀)) m) fun u e => by
    obtain ⟨a, b⟩ := eq_zero_of_bezout_low_degree (map_eval_ne_zero2 h₀) (z y₀) (Polynomial.ext fun i => (sylvester_row_dot _ i (u ∘ .inl) (u ∘ .inr)).symm.trans (by
      rw [Sum.elim_comp_inl_inr]; exact e i)) (by rw [show natDegree _ = m from hm]; exact ofFn_degree_lt _)
    exact funext (Sum.rec (congrFun (injective_ofFn m (a.trans (map_zero _).symm))) (congrFun (injective_ofFn m (b.trans (map_zero _).symm))))
  have cm : ∀ y, (ev y).mapMatrix (of fun p => sylvesterCoeffs F m (I p)) = of fun p => sylvesterCoeffs (F.map (ev y)) m (I p) := fun y =>
    Matrix.ext fun p q => by cases q <;> simp [sylvesterCoeffs, ← coeff_map, derivative_map]
  refine ⟨m, hm ▸ le y₀, I, mul_ne_zero (leadingCoeff_ne_zero.2 hFirstFamily) fun e => hI (by rw [← cm, ← RingHom.map_det, e, map_zero]), ?_⟩
  generalize (of fun p => sylvesterCoeffs F m (I p)) = M at cm
  have k : ∀ y, ev y (F.leadingCoeff * M.det) ≠ 0 → (radical4 (F.map (ev y))).natDegree = m ∧ ∀ k : Fin m,
      ev y M.det * (radical4 (F.map (ev y))).coeff k = ev y (-(M.adjugate *ᵥ fun p => (X ^ m * F.derivative).coeff (I p)) (.inr k)) := fun y h => by
    rw [map_mul, mul_ne_zero_iff, RingHom.map_det] at h
    obtain ⟨u, u1, hMax9⟩ := radical_mul_derivative (map_eval_ne_zero2 h.1) (z y)
    have d : (radical4 (F.map (ev y))).natDegree ≤ m := hMaxDegree _ ⟨y, h.1, rfl⟩
    have hMappedPoly := radical_monic (g := F.map (ev y))
    generalize radical4 (F.map (ev y)) = w at *
    have e : (ev y).mapMatrix M *ᵥ Sum.elim (fun k => (-u).coeff k) (fun k => w.coeff k) =
        -w.coeff m • ev y ∘ fun p => (X ^ m * F.derivative).coeff (I p) := funext fun p => by
      rw [cm]
      refine (sylvester_row_dot _ _ _ _).trans ?_
      rw [ofFn_coeff_eq_sub_leading d, ofFn_coeff_eq_sub_leading (by rw [natDegree_neg]; omega), coeff_eq_zero_of_natDegree_lt (p := -u) (by rw [natDegree_neg]; omega),
        Pi.smul_apply, Function.comp_apply, ← coeff_map (ev y), smul_eq_mul, ← coeff_C_mul, Polynomial.map_mul, ← derivative_map]
      refine congrArg (coeff · (I p)) ?_
      simp only [map_zero, map_neg, Polynomial.map_pow, map_X]
      linear_combination u1
    obtain rfl : w.natDegree = m := d.antisymm (le_natDegree_of_ne_zero fun t => hMappedPoly.ne_zero (by
      have := ofFn_coeff_eq_sub_leading d
      rw [t, neg_zero, zero_smul] at e
      rw [show (fun k : Fin m => w.coeff k) = 0 from funext fun k => congrFun (eq_zero_of_mulVec_eq_zero h.2 e) (.inr k), t] at this
      simpa using this.symm))
    refine ⟨rfl, fun k => ?_⟩
    have := congrFun (congrArg (((ev y).mapMatrix M).adjugate *ᵥ ·) e) (.inr k)
    simp only [mulVec_mulVec, adjugate_mul, hMappedPoly.coeff_natDegree] at this
    rw [smul_mulVec, one_mulVec, mulVec_smul, ← RingHom.map_adjugate, ← RingHom.map_det] at this
    rw [map_neg, RingHom.map_mulVec]
    simpa using this
  intro j
  rcases lt_trichotomy j m with t | rfl | t
  · exact ⟨_, fun y h => ⟨(k y h).1, (k y h).2 ⟨j, t⟩⟩⟩
  · exact ⟨M.det, fun y h => ⟨(k y h).1, (congrArg _ ((congrArg _ (k y h).1.symm).trans radical_monic.coeff_natDegree)).trans (mul_one _)⟩⟩
  · exact ⟨0, fun y h => ⟨(k y h).1, by rw [coeff_eq_zero_of_natDegree_lt ((k y h).1.trans_lt t), mul_zero, map_zero]⟩⟩

end PureShimura2.LT.A.AuxiliaryBounds
