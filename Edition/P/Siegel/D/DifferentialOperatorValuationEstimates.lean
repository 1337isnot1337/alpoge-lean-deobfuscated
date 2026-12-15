/- Reading edition
Defines products of linear differential operators over index sets, bounds their
valuations, and uses them with integral hulls of transcendence bases to derive valuation
and integrality statements for algebraic elements.
-/

import P.Siegel.V.ValuationsOverPrimesAndDerivations

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

variable {K L Γ R : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

section op
variable (δ : Derivation ℤ L L) {Λ : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : Valuation L Γ}

theorem aeval_linear_factor_apply (p : ℕ × ℕ) (a : L) : aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (C (p.1 : ℤ) * X - C (p.2 : ℤ)) a = p.1 * δ a - p.2 * a := by simp
theorem diff_op_empty (a : L) : productOperator δ ∅ a = a := by simp [productOperator]
theorem diff_op_insert (hp : p ∉ Λ) (a : L) : productOperator δ (insert p Λ) a = p.1 * δ (productOperator δ Λ a) - p.2 * productOperator δ Λ a := by
  rw [← aeval_linear_factor_apply, productOperator, Finset.prod_insert hp, map_mul]; rfl
theorem diff_op_insert_right (hp : p ∉ Λ) (a : L) : productOperator δ (insert p Λ) a = productOperator δ Λ (p.1 * δ a - p.2 * a) := by
  rw [← aeval_linear_factor_apply, productOperator, Finset.prod_insert hp, mul_comm, map_mul]; rfl
theorem diff_op_induction (S : L → Prop) (h : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) (Λ : Finset (ℕ × ℕ)) {a : L}
    (ha : S a) : S (productOperator δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rwa [diff_op_empty]
  | insert p Λ hp ih => rw [diff_op_insert δ hp]; exact h _ _ _ ih
theorem diff_op_const_mul {c : L} (hc : δ c = 0) (Λ : Finset (ℕ × ℕ)) (a : L) : productOperator δ Λ (c * a) = c * productOperator δ Λ a := by
  induction Λ using Finset.induction_on with
  | empty => rw [diff_op_empty, diff_op_empty]
  | insert p Λ hp ih => rw [diff_op_insert δ hp, diff_op_insert δ hp, ih, δ.leibniz, hc, smul_zero, smul_eq_mul]; ring
theorem diff_op_comm_alg_equiv (g : L ≃ₐ[K] L) (hg : ∀ a, δ (g a) = g (δ a)) (Λ : Finset (ℕ × ℕ)) (a : L) :
    productOperator δ Λ (g a) = g (productOperator δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rw [diff_op_empty, diff_op_empty]
  | insert p Λ hp ih => simp only [diff_op_insert δ hp, ih, hg, map_sub, map_mul, map_natCast]
theorem valuation_nat_mul_le (v : Valuation L Γ) (n : ℕ) (a : L) : v (n * a) ≤ v a := by
  rw [v.map_mul]; exact mul_le_of_le_one_left' (valuation_natCast_le_one20 v n)
theorem valuation_diff_op_le (hL : ∀ a, v (δ a) ≤ v a) (Λ : Finset (ℕ × ℕ)) (a : L) : v (productOperator δ Λ a) ≤ v a :=
  diff_op_induction δ (fun x => v x ≤ v a) (fun x e m hx => v.map_sub_le ((valuation_nat_mul_le v e _).trans ((hL x).trans hx))
    ((valuation_nat_mul_le v m _).trans hx)) Λ le_rfl

def logBalancedWordCount (N k : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.range (N * k)).filter fun p => p.2 < p.1 * k
theorem mem_log_balanced_iff {N k e m : ℕ} : (e, m) ∈ logBalancedWordCount N k ↔ 1 ≤ e ∧ e ≤ N ∧ m < e * k := by
  simp only [logBalancedWordCount, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.trans_le (Nat.mul_le_mul_right k h.2.1)⟩, h.2.2⟩⟩
theorem card_log_balanced_le (N k : ℕ) : (logBalancedWordCount N k).card ≤ N * (N * k) := by
  refine (Finset.card_filter_le _ _).trans ?_; simp

theorem IsUniformizerLike.valuation_operator_le_pow [Algebra.IsAlgebraic K L] {q : K} (h : IsUniformizerLike v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (S : L → Prop)
    (hS : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) {N : ℕ} (hN : ∀ a, S a → (minpoly K a).natDegree ≤ N) (k : ℕ)
    {a : L} (ha : S a) (h1 : v a ≤ 1) : v (productOperator δ (logBalancedWordCount N k) a) ≤ v (algebraMap K L q) ^ k := by
  set z := algebraMap K L q
  have hZNe3 : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ (Λ : Finset (ℕ × ℕ)) (a : L), S a → v a ≤ 1 →
      (∀ p ∈ logBalancedWordCount N k, v z ^ p.2 ≤ v a ^ p.1 → p ∈ Λ) → v (productOperator δ Λ a) ≤ v z ^ k := by
    intro Λ
    induction Λ using Finset.strongInductionOn with
    | _ Λ ih =>
      intro a ha h1 hΛ
      by_cases hk : v a ≤ v z ^ k
      · exact (valuation_diff_op_le δ hL Λ a).trans hk
      have h0 : a ≠ 0 := by rintro rfl; simp at hk
      obtain ⟨e, m, he, hPowEq, hm⟩ := h.ord2 (Algebra.IsIntegral.isIntegral a) h0
      have hm0 : 0 ≤ m := (zpow_le_one_iff_right_of_lt_one₀ h.scaled_adjoint_product_nonneg h.lt).1 (hm ▸ pow_le_one₀ zero_le h1)
      have hs := congrArg v (derivation_pow_zpow_mul δ h0 hZNe3 e m)
      have hu := valuation_pow_mul_zpow_eq_one hZNe3 hm
      lift m to ℕ using hm0
      rw [v.map_mul, v.map_mul _ (_ - _), hu, one_mul, hz, div_self hZNe3, mul_one, Int.cast_natCast] at hs
      rw [zpow_natCast] at hm
      have hlt : v (e * δ a - m * a) < v a := by
        rw [← hs]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 (v.ne_zero_iff.2 h0)) (hL' _ hu.le)
      have hmLtMul : m < e * k := by
        have := pow_lt_pow_left₀ (not_le.1 hk) zero_le (show e ≠ 0 by omega)
        rw [hm, ← pow_mul, mul_comm] at this
        exact (pow_lt_pow_iff_right_of_lt_one₀ h.scaled_adjoint_product_nonneg h.lt).1 this
      have hp : (e, m) ∈ Λ := hΛ _ (mem_log_balanced_iff.2 ⟨he, hPowEq.trans (hN a ha), hmLtMul⟩) hm.ge
      rw [← Finset.insert_erase hp, diff_op_insert_right δ (Finset.notMem_erase _ _)]
      refine ih _ (Finset.erase_ssubset hp) _ (hS a e m ha) (hlt.le.trans h1) fun p hp' l =>
        Finset.mem_erase.2 ⟨?_, hΛ p hp' (l.trans (pow_le_pow_left' hlt.le _))⟩
      rintro rfl
      exact absurd (pow_lt_pow_left₀ hlt zero_le (show e ≠ 0 by omega)) (not_lt.2 (hm ▸ l))
  exact key _ a ha h1 fun p hp _ => hp

theorem diff_op_sub_scalar_lt {z : L} (hZNe3 : z ≠ 0) (hz : δ z = z) (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1)
    (k : ℕ) (Λ : Finset (ℕ × ℕ)) {s : L} (hs : v s ≤ v z ^ k) :
    v (productOperator δ Λ s - ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L) * s) < v z ^ k := by
  have hp0 : 0 < v z ^ k := pow_pos (zero_lt_iff.2 (v.ne_zero_iff.2 hZNe3)) k
  have hDerivPow : δ (z ^ k) = k * z ^ k := by
    induction k with
    | zero => simp
    | succ k _ => rw [δ.leibniz_pow, hz]; simp [pow_succ]
  have step : ∀ x, v x ≤ v z ^ k → v (δ x - k * x) < v z ^ k := fun x hx => by
    obtain ⟨x', rfl⟩ : ∃ x', x = z ^ k * x' := ⟨x / z ^ k, by field_simp⟩
    rw [v.map_mul, v.map_pow] at hx
    have e : δ (z ^ k * x') - k * (z ^ k * x') = z ^ k * δ x' := by
      rw [δ.leibniz, hDerivPow, smul_eq_mul, smul_eq_mul]; ring
    rw [e, v.map_mul, v.map_pow]
    exact mul_lt_of_lt_one_right hp0 (hL' _ ((mul_le_iff_le_one_right hp0).1 hx))
  induction Λ using Finset.induction_on with
  | empty => simpa [diff_op_empty] using hp0
  | insert p Λ hp ih =>
    rw [diff_op_insert δ hp, Finset.prod_insert hp, Int.cast_mul]
    set n : L := ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L)
    have e : p.1 * δ (productOperator δ Λ s) - p.2 * productOperator δ Λ s - (((p.1 : ℤ) * k - p.2 : ℤ) : L) * n * s =
        p.1 * (δ (productOperator δ Λ s) - k * productOperator δ Λ s) + (((p.1 : ℤ) * k - p.2 : ℤ) : L) * (productOperator δ Λ s - n * s) := by
      push_cast; ring
    rw [e]
    refine v.map_add_lt ((valuation_nat_mul_le v _ _).trans_lt (step _ ((valuation_diff_op_le δ hL Λ s).trans hs))) ?_
    rw [v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_intCast_le_one10 v _)) ih

theorem IsUniformizerLike.valuation_le_pow_of_approx {q : K} (h : IsUniformizerLike v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (N M : ℕ) {s : L} (h1 : v s ≤ 1) {b : K}
    (hb : v (s - algebraMap K L b) ≤ v (algebraMap K L q) ^ M)
    (hD : ∀ k < M, v (productOperator δ (logBalancedWordCount N k) s) < v (algebraMap K L q) ^ k) : v s ≤ v (algebraMap K L q) ^ M := by
  set z := algebraMap K L q
  have hZNe3 : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ k ≤ M, v s ≤ v z ^ k := by
    intro k
    induction k with
    | zero => intro _; rwa [pow_zero]
    | succ k ih =>
      intro hk
      have h2 := v.map_sub_lt (hD k hk) (diff_op_sub_scalar_lt δ hZNe3 hz hL hL' k (logBalancedWordCount N k) (ih (by omega)))
      rw [sub_sub_cancel, v.map_mul, valuation_intCast_eq_one h.nat (Finset.prod_ne_zero_iff.2 fun p hp => by
        have := (mem_log_balanced_iff (e := p.1) (m := p.2)).1 hp
        have h3 : (p.2 : ℤ) < p.1 * k := by exact_mod_cast this.2.2
        omega), one_mul] at h2
      have h3 : v (s - algebraMap K L b) ≤ v z ^ (k + 1) := hb.trans (pow_le_pow_of_le_one zero_le h.lt.le hk)
      have h4 := v.map_sub_lt h2 (h3.trans_lt (pow_lt_pow_right_of_lt_one₀ h.scaled_adjoint_product_nonneg h.lt (Nat.lt_succ_self k)))
      rw [sub_sub_cancel] at h4
      have h5 : v (algebraMap K L b) ≤ v z ^ (k + 1) := by
        by_cases hNonneg6 : b = 0
        · simp [hNonneg6]
        obtain ⟨m, hm⟩ := h.zp b hNonneg6
        rw [hm, ← zpow_natCast] at h4 ⊢
        have := (zpow_lt_zpow_iff_right_of_lt_one₀ h.scaled_adjoint_product_nonneg h.lt).1 h4
        exact zpow_le_zpow_right_of_le_one₀ h.scaled_adjoint_product_nonneg h.lt.le (by push_cast; omega)
      simpa using v.map_add_le h3 h5
  exact key M le_rfl
end op

section clear
variable {j : R →+* L} [IsAlgClosed L] [Algebra.IsAlgebraic K L] [IsDomain R] [UniqueFactorizationMonoid R]

theorem IsSpanQuotient.clear (hF : IsSpanQuotient K j) (hQ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) {a : L} {w : R} (hw : w ≠ 0)
    (h : ∀ π, Prime π → ¬ π ∣ w → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g a ∈ O) :
    ∃ n : ℕ, j.IsIntegralElem (j w ^ n * a) := by
  classical
  have ev : ∀ π ∈ (UniqueFactorizationMonoid.factors w).toFinset, ∀ᶠ n : ℕ in Filter.atTop, ∃ O, Over j π O ∧
      ∀ g : L ≃ₐ[K] L, g a * j π ^ n ∈ O := fun π hπ => by
    have hp := UniqueFactorizationMonoid.prime_of_factor π (Multiset.mem_toFinset.1 hπ)
    obtain ⟨O, hO⟩ := exists_valuation_over_prime R L j π hF.inj hp
    obtain ⟨q, hq⟩ := hF.mem π
    have hd := hO.additional_joint_input_proof hF hp (fun n hn d => hp.not_isUnit (isUnit_of_dvd_unit d (hQ n hn))) hq
    refine ((Filter.eventually_all_finite ((minpoly K a).rootSet_finite L)).2 fun ρ _ => hd.exists_pow_mul_mem6 ρ).mono
      fun n hn => ⟨O, hO, fun g => ?_⟩
    rw [hq, ← O.valuation_le_one_iff]
    refine hn _ (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩)
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 ev).exists
  refine ⟨n, hF.integral_of_monic_relation 0 1 (by simpa using j.isIntegralElem_map (x := 0)) fun π hπ _ => ?_⟩
  simp only [map_mul, map_pow, hF.isAut_unipotent_real]
  by_cases d : π ∣ w
  · obtain ⟨π', h1, h2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw hπ.irreducible d
    obtain ⟨O, hO, hg⟩ := hn π' (Multiset.mem_toFinset.2 h1)
    obtain ⟨w', rfl⟩ := h2.symm.dvd.trans d
    refine ⟨O, hO.of_dvd5 (UniqueFactorizationMonoid.prime_of_factor π' h1) hπ h2.dvd, fun g => ?_⟩
    have := mul_mem (hg g) (pow_mem (hO w').1 n)
    convert this using 1
    rw [map_mul]; ring
  · obtain ⟨O, hO, hg⟩ := h π hπ d
    exact ⟨O, hO, fun g => mul_mem (pow_mem (hO w).1 n) (hg g)⟩
end clear

theorem trivial_of_quartic_vanish {E ι : Type} [Field E] {v : Valuation L Γ} (h : ∀ n : ℕ, n ≠ 0 → v n = 1) [Finite ι] (S : E → Prop)
    (h0 : S 0) (hS : ∀ x y (m : ℕ), S x → S y → S (x - m * y)) (l : ι → E → L)
    (hl : ∀ i x y (m : ℕ), l i (x - m * y) = l i x - m * l i y) (h1 : ∀ i x, S x → v (l i x) ≤ 1) (B : Finset ι)
    (hB : ∀ i ∈ B, ∃ x, S x ∧ v (l i x) = 1) :
    ∃ y, S y ∧ (∀ i ∈ B, v (l i y) = 1) ∧ ∀ x, S x → ∃ m : ℕ, ∀ i ∈ B, v (l i (x - m * y)) = 1 := by
  classical
  have key : ∀ x y, S x → S y → ∃ m : ℕ, ∀ i, v (l i x) = 1 ∨ v (l i y) = 1 → v (l i (x - m * y)) = 1 := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := card_avoiding_permutations_bound (fun i m => v (l i y) = 1 ∧ v (l i x - m * l i y) < 1)
      fun i m m' a a' => nat_residue_unique h a.1 a.2 a'.2
    refine ⟨m, fun i hi => ?_⟩
    rcases (h1 i y hy).eq_or_lt with e | e
    · exact (h1 i _ (hS x y m hx hy)).eq_or_lt.resolve_right fun a => hm i ⟨e, hl i x y m ▸ a⟩
    · have e' := hi.resolve_right e.ne
      rw [hl, v.map_sub_eq_of_lt_left (e' ▸ (valuation_nat_mul_le v m _).trans_lt e), e']
  have : ∃ y, S y ∧ ∀ i ∈ B, v (l i y) = 1 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0, h0, by simp⟩
    | insert i B _ ih =>
      obtain ⟨y, hy, a⟩ := ih fun k hk => hB k (Finset.mem_insert_of_mem hk)
      obtain ⟨x, hx, b⟩ := hB i (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ := key x y hx hy
      exact ⟨_, hS x y m hx hy, fun k hk => hm k ((Finset.mem_insert.1 hk).imp (fun e : k = i => e ▸ b) (a k))⟩
  obtain ⟨y, hy, a⟩ := this
  exact ⟨y, hy, a, fun x hx => (key x y hx hy).imp fun m hm i hi => hm i (.inr (a i hi))⟩

section hPackage
variable [CharZero L] {σ : Type} {T : σ → L}

theorem has_small_quotient_of_closure {j : R →+* L} (hj : Function.Injective j) (hm : ∀ x, j x ∈ baseKernel T)
    (hT : ∀ i, T i ∈ Subfield.closure (Set.range j)) : IsSpanQuotient (baseKernel T) j := by
  refine ⟨hj, fun x => ⟨⟨_, hm x⟩, rfl⟩, fun b => ?_⟩
  have h1 : (b : L) ∈ Subfield.closure (Set.range j) :=
    (IntermediateField.adjoin_le_iff (T := (Subfield.closure (Set.range j)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q)).2 (Set.range_subset_iff.2 hT) b.2
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h1
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem has_small_quotient_adjoin (h : AlgebraicIndependent ℚ T) : IsSpanQuotient (baseKernel T) (intPolyEval T) :=
  has_small_quotient_of_closure (eval_hom_injective h) (aeval_mem _ (var_mem_adjoin T)) fun i => Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

theorem discrete_of_over_var (h : AlgebraicIndependent ℚ T) {i : σ} {O : ValuationSubring L} (hO : Over (intPolyEval T) (MvPolynomial.X i) O) :
    IsUniformizerLike O.valuation (⟨T i, var_mem_adjoin T i⟩ : baseKernel T) :=
  hO.additional_joint_input_proof (has_small_quotient_adjoin h) MvPolynomial.X_prime (fun n hn d => by
    have := map_dvd MvPolynomial.constantCoeff d
    simp at this; exact hn this) (by simp)

theorem second_joint_condition4 : EigenDecomposition := by
  intro n L _ _ _ T hT O a hO h0
  haveI := hT.isAlgebraic_field
  exact (discrete_of_over_var hT.1 hO).ord2 (Algebra.IsIntegral.isIntegral a) h0

theorem Over.integralHull {O : ValuationSubring L} {π : MvPolynomial σ ℤ} (hO : Over (intPolyEval T) π O) {a : L} (h : a ∈ integralHull T) :
    a ∈ O := (mem_all_valuation_iff_integral _).1 (mem_integral_hull_iff_integral.1 h) O fun x => (hO x).1

def project2 (E : IntermediateField K L) (g : L ≃ₐ[K] L) : E →ₐ[K] L := (g : L →ₐ[K] L).comp E.val

theorem embedding_mem_integral_hull [IsAlgClosed L] [Algebra.IsAlgebraic (baseKernel T) L] {E : IntermediateField (baseKernel T) L} (ι : E →ₐ[baseKernel T] L)
    {a : E} (h : (a : L) ∈ integralHull T) : ι a ∈ integralHull T := by
  obtain ⟨g, hg⟩ := exists_algEquiv_extending E ι
  rw [← hg]; exact integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) h

theorem valuation_transfer : ConjugateValuationTransport := by
  intro n L _ _ _ T hT O O' rangeSubfield2 _ hO hOPrime
  classical
  haveI := hT.isAlgebraic_field
  have d := discrete_of_over_var hT.1 hO
  have d' := discrete_of_over_var hT.1 hOPrime
  by_contra hn
  have : ∀ ι : rangeSubfield2 →ₐ[baseKernel T] L, ∃ s : rangeSubfield2, (∀ σ : rangeSubfield2 →ₐ[baseKernel T] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : rangeSubfield2, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : rangeSubfield2, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.comap2 ι).valuation_le_one_transfer (d'.comap2 rangeSubfield2.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := exists_nat_shift_unit_valuation (K := baseKernel T) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact valuation_natCast_le_one20 _ m)
    have e : (((a - m)⁻¹ : rangeSubfield2) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (valuation_natCast_le_one20 _ m))
  choose s s1 s2 mulVec_eq_zero_of_det_ne_zero using this
  let x : rangeSubfield2 := ∏ i, s i
  set N := (minpoly (baseKernel T) (x : L)).natDegree
  have h1 : (x : L) ^ N / T 0 ∈ O' := mem_of_minpoly_coeffs_mem (K := baseKernel T) O' fun i =>
    hO.target_matches (has_small_quotient_adjoin hT.1) MvPolynomial.X_prime hOPrime (minpoly_coeff_mem2 O.toSubring (fun g => by
      have l : O.valuation (project2 rangeSubfield2 g x) < 1 := by
        simp only [x, map_prod]; exact prod_lt_one_of_factor_lt_one (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have routing_lower_bound := d.twice_pow_le (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, alg_equiv_fixes_var, map_div₀, map_pow]
      exact div_le_one_of_le₀ routing_lower_bound zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => mulVec_eq_zero_of_det_ne_zero i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (show 0 < O'.valuation (T 0) from d'.scaled_adjoint_product_nonneg)] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem integral_multiplier_exists : uniformApprox := by
  intro n L _ _ _ T hT O rangeSubfield2 _ 𝔪 f k hk2 hO hf h
  classical
  haveI := hT.isAlgebraic_field
  have d := discrete_of_over_var hT.1 hO
  have : ∀ ι : rangeSubfield2 →ₐ[baseKernel T] L, ∃ (α : rangeSubfield2) (h : (α : L) ∈ integralHull T), ⟨α, h⟩ ∉ 𝔪 ∧ ι α * ι f ∈ O := fun ι => by
    by_cases hι : ι f ∈ O
    · exact ⟨1, one_mem _, (Ideal.ne_top_iff_one _).1 hk2.ne_top, by simpa using hι⟩
    have := mt (h ι) hι
    simp only [not_forall] at this
    obtain ⟨b, hb, l, hm⟩ := this
    set N := (minpoly (baseKernel T) (ι b)).natDegree
    refine ⟨b ^ (N * k), pow_mem hb _, fun e => hm (hk2.mem_of_pow_mem (N * k) e), ?_⟩
    have routing_lower_bound := d.twice_pow_le (Algebra.IsIntegral.isIntegral _) l le_rfl
    obtain ⟨g, hg⟩ := exists_algEquiv_extending rangeSubfield2 ι
    have h3 := (O.valuation_le_one_iff _).2 (hO.integralHull (integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) hf))
    rw [RingHom.coe_coe, map_mul, map_pow, alg_equiv_fixes_var, hg, map_mul, map_pow] at h3
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_pow, pow_mul]
    exact (mul_le_mul' (pow_le_pow_left' routing_lower_bound k) le_rfl).trans h3
  choose α a1 a2 a3 using this
  have hα : ((∏ i, α i : rangeSubfield2) : L) ∈ integralHull T := by rw [IntermediateField.coe_prod]; exact prod_mem fun i _ => a1 i
  refine ⟨∏ i, α i, hα, fun e => ?_, mem_integral_hull_iff_integral.2 ((has_small_quotient_adjoin hT.1).integral_of_monic_relation (MvPolynomial.X 0) k ?_ fun π hπ hPiSpec =>
    ⟨O, hO.of_dvd5 MvPolynomial.X_prime hπ hPiSpec, fun g => ?_⟩)⟩
  · have e' : (⟨_, hα⟩ : integralHull T) = ∏ i, ⟨α i, a1 i⟩ := Subtype.ext (by simp)
    rw [e'] at e
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact a2 i hi
  · rw [← mem_integral_hull_iff_integral, eval_hom_apply, MvPolynomial.aeval_X, mul_left_comm]; exact mul_mem hα hf
  · change project2 rangeSubfield2 g ((∏ i, α i) * f) ∈ O
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (project2 rangeSubfield2 g)), mul_assoc, map_mul, map_mul, map_prod]
    exact mul_mem (prod_mem fun i _ => hO.integralHull (embedding_mem_integral_hull _ (a1 i))) (a3 _)
end hPackage

end Siegel2.FrobeniusProjectiveFiltration
