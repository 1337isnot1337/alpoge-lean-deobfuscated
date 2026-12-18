/- Reading edition
Bounds the number of parameter values producing double roots by four times the degree,
using valuation estimates for linear factors and polynomial values over a transcendental
model element.
-/

import P.AdditionalResults.D.DerivationEstimateInScalingLimits
import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.IntersectionCountBound
open Filter BoundContext ArithmeticBackground ENNReal Polynomial
noncomputable section

theorem bad_place_mass_le_height {ι : Type} [Fintype ι] (σ : InfiniteDepthScaling) (s : ι → σ.Q) (h : ∀ a ∈ embed2 s, σ.Small2 a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.placeMass {q | (σ.placeSubring2 q).valuation (s i) ≠ maxValuation2 (σ.placeSubring2 q) s} ≤ σ.indicatorWeight s := by
  have h1 := σ.eval_zero_eq_one s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.placeMass _), ← σ.placeMass_exists_not_mem_eq_zero (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.placeMass_mono _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.placeMass_union_le _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.placeSubring2 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.placeSubring2 q).valuation).2 (h0 j))
  have := (σ.uniformizer_properties q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.placeSubring2 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.placeSubring2 q).valuation (σ.uniformizer7 q))] at this

theorem maxVal_one_pair {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : maxValuation2 O ![1, a] = max 1 (O.valuation a) := by
  simp [maxValuation2, Finset.univ_fin2]

theorem exists_model_for_weighted_support : ∃ (σ : InfiniteDepthScaling) (T : σ.Q), σ.Small2 T ∧ σ.indicatorWeight ![1, T] = 1 ∧ Transcendental Qbar T := by
  have hh : ∀ n : ℕ, algebraicTupleLogHeight ![1, ((n + 1 : ℕ) : Qbar)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty HeightElimination := ⟨HeightElimination.gen fun _ : Unit => 1⟩
    have h1 := (affineHeight_comp_embedding K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (logHouse_comp_ringHom (algebraMap ℚ K.F) _)
    rw [logHouse, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg algebraicTupleLogHeight (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, hLogEq, hn⟩ : ∃ (σ : InfiniteDepthScaling) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : Qbar) :=
    ⟨_, σ.rep_coe fun i => ((n i + 1 : ℕ) : Qbar)⟩
  have g : σ.indicatorWeight ![1, T] = 1 := (σ.ultraproduct_congr ((r.and σ.eventually_rep_one).mono fun i h => Eq.trans (congrArg algebraicTupleLogHeight
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (hLogEq i)))).trans σ.ultralimit_scale_eq_one
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ Qbar), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := badPlaceMass_bounded_on_field ⊥
    have := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => badPlaceMass (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one Qbar T
      (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.represents_const c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] {O : ValuationSubring Ω} (hO : Over Qbar O) {T : Ω}
include hO

theorem valuation_algebraMap_eq_one {c : Qbar} (h : c ≠ 0) : O.valuation (algebraMap Qbar Ω c) = 1 := hO.valuation_algebraMap_eq_one9 h

theorem valuation_aeval_le2 {a : Qbar[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem linear_factor_valuation_cases (P : Qbar) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := valuation_aeval_le2 hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem valuation_eq_one_of_nonroot {P : Qbar} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : Qbar[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := valuation_aeval_le2 hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, valuation_algebraMap_eq_one hO h0]
  rw [valuation_algebraMap_eq_one hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem height_polynomial_values_le {σ : InfiniteDepthScaling} {T : σ.Q} (g1 : σ.indicatorWeight ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → Qbar[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.indicatorWeight (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.ultralimit_height_const 0).trans_le zero_le
  have := σ.mul_height_le_of_valuation_bound2 _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, maxVal_one_pair]
    exact Finset.sup_le fun i _ => valuation_aeval_le2 hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem count2 {σ : InfiniteDepthScaling} {T : σ.Q} (hT : σ.Small2 T) (g1 : σ.indicatorWeight ![1, T] = 1) (tr : Transcendental Qbar T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.HasUltraPlaceBound j u m)
    {x : Fin 3 → Qbar[X]} (x0 : ∀ i, x i ≠ 0) (hDegX3 : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : Qbar} (c0 : c ≠ 0)
    (hcNe7 : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap Qbar σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap Qbar σ.Q c)
    (S : Finset Qbar) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : Qbar[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : Qbar[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.exists_restriction
  have hRootsProp : ∀ {ι : Type} (a : ι → Qbar[X]), ∀ y ∈ embed2 fun i => aeval T (a i), σ.Small2 y := by
    have : ∀ a : Qbar[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.exists_pow_tuple_valuation_height ![1, T] (S.card * 2)
  let l : S → Fin 2 → Qbar[X] := fun P => ![1, X - C P.1]
  have hLNe : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * maxValuation2 O a' ≤ O.valuation (j β₀) ^ 1 * maxValuation2 O a' ^ 0 :=
    fun O h => by
    rw [a1, maxVal_one_pair, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.height_add_mass_le_of_place_bounds a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one hcNe7) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.placeSubring2 q).valuation (aeval T (x i)) ≠ maxValuation2 (σ.placeSubring2 q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.placeSubring2 q).valuation (aeval T (l P 1)) ≠ maxValuation2 (σ.placeSubring2 q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (linear_factor_valuation_cases (σ.placeSubring_over q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have hEvalBound := σ.mul_height_le_of_valuation_bound2 ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have hValBound := (σ.placeMass_nonmax_coord_le _ (hRootsProp x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (height_polynomial_values_le g1 x hDegX3))
    have hSumBound := σ.placeMass_iUnion_le _ _ fun P : S => (bad_place_mass_le_height σ _ (hRootsProp (l P)) (fun i => n0 _ (hLNe P i)) 1).trans
      (height_polynomial_values_le g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 hEvalBound hValBound hSumBound
    have hTotalBound := hEvalBound.trans (m1.trans (add_le_add le_rfl ((σ.placeMass_union_le _ _).trans (add_le_add hValBound hSumBound))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast hTotalBound
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (linear_factor_valuation_cases hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have hValEqFirst := congrArg O.valuation hcNe7
    have hValEqThird := congrArg O.valuation h3
    have hNormLe := valuation_aeval_le2 hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, valuation_eq_one_of_nonroot hO e1 e2 (h1 _), valuation_algebraMap_eq_one hO c0, div_one, mul_one] at hValEqFirst
    rw [valuation_eq_one_of_nonroot hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at hValEqThird
    rw [e2, one_pow] at hNormLe
    refine ⟨β, ?_⟩
    rw [a1, maxVal_one_pair, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, hValEqFirst, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => valuation_eq_one_of_nonroot hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact hValEqThird.ge.trans (mul_le_of_le_one_right' hNormLe)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.placeSubring2 q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, valuation_algebraMap_eq_one (σ.placeSubring_over q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.placeSubring2 q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end SupplementaryConditions.IntersectionCountBound
