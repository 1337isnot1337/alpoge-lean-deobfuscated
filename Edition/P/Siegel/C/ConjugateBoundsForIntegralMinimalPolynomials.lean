/- Reading edition
Bounds roots of monic polynomials by coefficient size and splits minimal polynomials into
Galois conjugates, then combines these estimates to derive integral minimal polynomial
bounds and kernel test statements.
-/

import P.Siegel.P.PolynomialGrowthAndVandermondeBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

theorem norm_root_le7 {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem diagonalEqualizer.topPath {D : ℕ} {B : ℝ} (h : 0 ≤ B) : diagonalEqualizer T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [val_zero2, norm_zero]; positivity⟩

theorem scaled_conjugate_product_coeff_bounded (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, diagonalEqualizer T (t * r) D B) (k : ℕ) :
    diagonalEqualizer T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using diagonalEqualizer.one2
    | succ k => simpa [coeff_one] using diagonalEqualizer.topPath (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).neg2.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).sub2 (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem bounded_of_monic_root_bounded {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, diagonalEqualizer T (p.coeff k) ((p.natDegree - k) * D) B) : diagonalEqualizer T a D (p.natDegree * B) := by
  have ha : a ∈ integralHull T := mem_ic_of_monic_root hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => norm_root_le7 (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ integralClosureSubring T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).mem_adjoin (pow_mem (rational_hull_of_integral ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, val_zero2,
      val_add20 φ (sum_mem m) (pow_mem (rational_hull_of_integral ha) _), val_sum12 φ _ m, valuation_pow2 φ (rational_hull_of_integral ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [val_mul52 φ (h k (Finset.mem_range.1 hk)).mem_adjoin (pow_mem (rational_hull_of_integral ha) k), valuation_pow2 φ (rational_hull_of_integral ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem polyBounded_of_algebraic_bound (h0 : GlobalSections2) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : diagonalEqualizer T (intPolyEval T f) D B) : HasPermutationExpansion f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [eval_hom_apply, val_aeval6 φ (var_mem_rational_hull T)] at this
  simpa only [hφ] using this

theorem minpoly_map_eq_prod_conjugates {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := normal_of_alg_closure (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem exists_integral_monic_minpoly_lift (h0 : GlobalSections2) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ integralHull T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = indexWeight T a ∧
    p.map (intPolyEval T) = (minpoly (baseKernel T) a).map (algebraMap (baseKernel T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      diagonalEqualizer T (intPolyEval T t * a) D B → ∀ k, HasPermutationExpansion (t ^ (indexWeight T a - k) * p.coeff k) ((indexWeight T a - k) * D) ((2 * B) ^ indexWeight T a) := by
  have := hT.isAlgebraic_field
  have hF := has_small_quotient_adjoin hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := intPolyEval T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.exists_preimage_of_isIntegral (mem_integral_hull_iff_integral.1 (minpoly_coeff_mem2 (integralHull T) (fun g => integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := baseKernel T) a)).map (algebraMap (baseKernel T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => polyBounded_of_algebraic_bound h0 hT ?_⟩
  obtain ⟨s, s1, s2, hSSpec⟩ := minpoly_map_eq_prod_conjugates (K := baseKernel T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, indexWeight, ← s1]
  refine scaled_conjugate_product_coeff_bounded _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := hSSpec r hr
  have := h.isAut_unipotent_real g
  rwa [map_mul, hF.isAut_unipotent_real] at this

theorem integral_minpoly_bounds_of_models (h0 : GlobalSections2) : MinpolyLiftBound := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_integral_monic_minpoly_lift h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem kernel_test_polynomials_of_models (h0 : GlobalSections2) (hStep16 : hErrorNonneg2) : HeightBoundStatement4 := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => bounded_of_monic_root_bounded hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (has_small_quotient_adjoin hT.1).exists_preimage_of_isIntegral (b := ⟨a, hK⟩) (mem_integral_hull_iff_integral.1 h.1)
    exact ⟨f, hf, polyBounded_of_algebraic_bound h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := exists_integral_monic_minpoly_lift h0 hT ha
    have hd : (p.map (intPolyEval T)).natDegree = indexWeight T a := (h1.natDegree_map _).trans h2
    have := bounded_of_monic_root_bounded (T := T) (a := a) (D := D) (B := (2 * B) ^ indexWeight T a) (one_le_pow₀ (by linarith)) (h1.map (intPolyEval T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact diagonalEqualizer.doubleCoverPoly ((hStep16 σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end Siegel2.FrobeniusProjectiveFiltration
