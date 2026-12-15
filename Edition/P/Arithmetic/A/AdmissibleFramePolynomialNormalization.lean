/- Reading edition
Combines valuation bounds, residue field factorizations, and division at supported points
to normalize every nonzero field element by a coprime polynomial quotient under the
admissible frame hypotheses.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace FrameNormalization

theorem norm_prime_lt_one2 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast _ p).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem exists_admissible_radius_at_zero (p : ℕ) [Fact p.Prime] (c : PadicAlgCl p) (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨(p : PadicAlgCl p), Or.inr rfl, ?_, norm_prime_lt_one2 p, ?_⟩
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · simp only [norm_zero, max_eq_right (norm_nonneg _)]
      exact norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hRhoPos : ρ ≠ 0 := by rintro rfl; simp at hρ; exact hc0 hρ.symm
    have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.mpr hRhoPos
    have hRhoIneq : ‖ρ‖ < 1 := by
      by_contra h
      replace h := le_of_not_gt h
      have : 1 ≤ ‖ρ‖ ^ 2 := one_le_pow₀ h
      linarith
    refine ⟨ρ, Or.inr rfl, hRhoPos, hRhoIneq, ?_⟩
    simp only [norm_zero, max_eq_right (norm_nonneg _)]
    rw [← hn]
    nlinarith

theorem norm_coeff_mul_le_one {p : ℕ} [Fact p.Prime] {A B : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(A * B).coeff m‖ ≤ 1 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) (hB _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mul_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η s t : F} {c : PadicAlgCl p} (hs : s ∈ compare_of_coordinate_dependence z c η) (ht : t ∈ compare_of_coordinate_dependence z c η) :
    s * t ∈ compare_of_coordinate_dependence z c η := by
  classical
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', B', hA', hB', hFactor9, rfl⟩ := ht
  refine ⟨A * A', B * B', norm_coeff_mul_le_one hA hA', norm_coeff_mul_le_one hB hB', ?_, ?_⟩
  · have h : (B * B').coeff 0 = B.coeff 0 * B'.coeff 0 := by
      exact map_mul MvPolynomial.constantCoeff B B'
    rw [h, norm_mul, hB0, hFactor9, one_mul]
  · rw [div_mul_div_comm, map_mul, map_mul]

theorem exists_scalar_mul_integral_poly2 (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ (κ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)),
      (∀ m, ‖A'.coeff m‖ ≤ 1) ∧ A = MvPolynomial.C κ * A' := by
  by_cases hA : A = 0
  · exact ⟨0, 0, fun m => by simp, by simp [hA]⟩
  obtain ⟨m0, hm0, hmax⟩ := A.support.exists_max_image (fun m => ‖A.coeff m‖)
    (MvPolynomial.support_nonempty.mpr hA)
  have hκ : A.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  refine ⟨A.coeff m0, MvPolynomial.C (A.coeff m0)⁻¹ * A, fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv]
    have hpos : 0 < ‖A.coeff m0‖ := norm_pos_iff.mpr hκ
    rw [inv_mul_le_iff₀ hpos, mul_one]
    by_cases hm : m ∈ A.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hpos.le
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ, MvPolynomial.C_1, one_mul]

theorem aeval_integral_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {A : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨A, 1, hA, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem exists_scalar_mul_frame_quotient (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ)
    (g : F) : ∃ (κ : PadicAlgCl p) (s t : F), s ∈ compare_of_coordinate_dependence z c η ∧ t ∈ compare_of_coordinate_dependence z c η ∧ t ≠ 0 ∧
      g = algebraMap (PadicAlgCl p) F κ * s / t := by
  have hg :
      g ∈ adjoin (PadicAlgCl p) (Set.range ![z, algebraMap (PadicAlgCl p) F c / z, η]) := by
    have h1 : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; trivial
    refine adjoin_le_iff.mpr ?_ h1
    intro x hx
    apply subset_adjoin
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff _ _ g).mp hg
  by_cases hg0 : g = 0
  · refine ⟨0, 0, 1, ?_, ?_, one_ne_zero, by simp [hg0]⟩
    · simpa using aeval_integral_mem_frame p (z := z) (η := η) (c := c) (A := 0) (fun m => by simp)
    · simpa using aeval_integral_mem_frame p (z := z) (η := η) (c := c) (A := 1)
        (fun m => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp)
  obtain ⟨kappaR, r', hr', rfl⟩ := exists_scalar_mul_integral_poly2 p r
  obtain ⟨κs, s', hs', rfl⟩ := exists_scalar_mul_integral_poly2 p s
  simp only [map_mul, MvPolynomial.aeval_C] at hrs
  have hden : algebraMap (PadicAlgCl p) F κs *
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 := by
    intro h; apply hg0; rw [hrs, h, div_zero]
  have hκs : algebraMap (PadicAlgCl p) F κs ≠ 0 := left_ne_zero_of_mul hden
  have ht : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 :=
    right_ne_zero_of_mul hden
  refine ⟨kappaR / κs, _, _, aeval_integral_mem_frame p hr', aeval_integral_mem_frame p hs', ht, ?_⟩
  rw [hrs, map_div₀]
  field_simp

theorem lt_of_dim_lt11 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : size2 γ < size2 δ) : γ < δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd d
  rw [Prod.Lex.lt_iff]
  exact Or.inl hl

theorem eq_of_dim_order_eq3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : size2 γ = size2 δ) (ho : secondaryOrder γ = secondaryOrder δ) :
    γ = δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem dim_order_one6 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp⟩

theorem lt_one_of_dim_zero_order_one2 {γ : Γ} (hl : size2 γ = 0) (ho : secondaryOrder γ = 1) : γ < 1 := by
  have hγ : γ ≠ 0 := by rintro rfl; simp [secondaryOrder] at ho
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd 1
  rw [Prod.Lex.lt_iff]
  right
  simp only [toAdd_one]
  constructor
  · simpa using hl
  · show _ < (0 : ℤ)
    omega

theorem valuation_mul_sub_mul_lt_one2 {F : Type} [Field F] (w : Valuation F Γ) {a b a' b' : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (h' : w (a' - b') < 1) (hb' : w b' ≤ 1) :
    w (a * a' - b * b') < 1 := by
  have ha : w a ≤ 1 := by
    have e : a = (a - b) + b := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le h.le hb)
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h'
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hb') h

theorem valuation_pow_sub_pow_lt_one2 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (n : ℕ) : w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_lt_one2 w ih (by rw [map_pow]; exact pow_le_one' hb n) h hb

theorem valuation_prod_sub_prod_lt_one2 {F α : Type} [Field F] (w : Valuation F Γ) (s : Finset α) (a b : α → F)
    (h : ∀ i ∈ s, w (a i - b i) < 1) (hb : ∀ i ∈ s, w (b i) ≤ 1) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hs : ∀ i ∈ s, w (b i) ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    exact valuation_mul_sub_mul_lt_one2 w (h j (Finset.mem_insert_self j s)) (hb j (Finset.mem_insert_self j s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hs)
      (by rw [map_prod]; exact Finset.prod_le_one fun i hi => hs i hi)

theorem valuation_aeval_le_one12 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (hg : ∀ i, w (g i) ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : w (MvPolynomial.aeval g A) ≤ 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply w.map_sum_le
  intro d _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hA d)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hg i) _)

theorem valuation_aeval_sub_eval_lt_one2 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval g A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval x A)) < 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    MvPolynomial.eval_eq, map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt one_ne_zero
  intro d _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw _ (hA d))) (by
    exact valuation_prod_sub_prod_lt_one2 w _ _ _ (fun i _ => valuation_pow_sub_pow_lt_one2 w (hg i) (hw _ (hx i)) _)
      (fun i _ => by rw [map_pow]; exact pow_le_one' (hw _ (hx i)) _))

theorem frame_val_lt_of_norm_lt (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg _))
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm hvt)
  · apply lt_of_dim_lt11 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)) hvt
    rw [H.norm, H.norm]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem frame_val_lt_one_of_norm_lt_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  have := frame_val_lt_of_norm_lt p H a ρ (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, map_one] at this

theorem frame_val_eq_one_of_norm_eq_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have ht : t ≠ 0 := by rintro rfl; simp at h
  apply eq_of_dim_order_eq3 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
  · rw [H.norm, h, Real.log_one, dim_order_one6.1]
  · rw [H.real, dim_order_one6.2]

theorem frame_val_le_one_of_norm_le_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ : PadicAlgCl p) (t : PadicAlgCl p) (h : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (frame_val_lt_one_of_norm_lt_one p H a ρ h).le
  · exact (frame_val_eq_one_of_norm_eq_one p H a ρ h).le

theorem place_scalar_eq_one2 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = 1 :=
  eq_of_dim_order_eq3 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
    (by rw [hu.1, dim_order_one6.1]) (by rw [hu.2, dim_order_one6.2])

theorem valuation_aeval_div_le_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (h1 : w (algebraMap (PadicAlgCl p) F (MvPolynomial.eval x B)) = 1) :
    w (MvPolynomial.aeval g A / MvPolynomial.aeval g B) ≤ 1 := by
  have hPointwiseLe : ∀ i, w (g i) ≤ 1 := fun i => by
    have e : g i = (g i - algebraMap (PadicAlgCl p) F (x i)) +
        algebraMap (PadicAlgCl p) F (x i) := by
      ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (hg i).le (hw _ (hx i)))
  have hB1 : w (MvPolynomial.aeval g B) = 1 := by
    have := valuation_aeval_sub_eval_lt_one2 p w hw g x hx hg B hB
    rw [← h1] at this
    exact (w.map_eq_of_sub_lt this).trans h1
  rw [map_div₀, hB1, div_one]
  exact valuation_aeval_le_one12 p w hw g hPointwiseLe A hA

theorem eval_ne_zero_of_unit_constant (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : MvPolynomial.eval x B ≠ 0 := by
  have h := valuation_aeval_sub_eval_lt_one2 p (H.v 0 0) (frame_val_le_one_of_norm_le_one p H 0 0) (algebraMap (PadicAlgCl p) F ∘ x) 0
    (fun i => by simp)
    (fun i => by
      rw [Function.comp_apply, Pi.zero_apply, map_zero, sub_zero]
      exact frame_val_lt_one_of_norm_lt_one p H 0 0 (hx i)) B hB
  rw [MvPolynomial.aeval_algebraMap_apply,
    show MvPolynomial.aeval x B = MvPolynomial.eval x B from rfl,
    MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h
  intro h0
  rw [h0, map_zero, zero_sub, Valuation.map_neg, frame_val_eq_one_of_norm_eq_one p H 0 0 hB0] at h
  exact lt_irrefl _ h

theorem frame_mem_valuation_bounds (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) : (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ s ≤ 1) ∧ ∀ a, InOpenDiscOrAnnulus c a → H.u a s ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  refine ⟨fun a ρ hAdm2 => ?_, fun a ha => ?_⟩
  · have hA7 : ‖a‖ < 1 := by
      rcases hAdm2.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hρ := hAdm2.2.1
    have hRhoZero : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (Polynomial.C ρ * Polynomial.X + Polynomial.C a) = z := by
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      field_simp
      ring
    have hWitness := H.coneMetricMatrix a ρ hAdm2 (Polynomial.C ρ * Polynomial.X + Polynomial.C a)
    rw [hz] at hWitness
    have hLt : H.v a ρ z < 1 := by
      rw [hWitness, Finset.sup_lt_iff (lt_of_le_of_lt bot_le zero_lt_one)]
      intro n _
      apply frame_val_lt_one_of_norm_lt_one p H a ρ
      rcases n with _ | _ | n <;> simp [Polynomial.coeff_C, hA7, hAdm2.2.2.1]
    have hle : ∀ n, (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n ≠ 0 →
        H.v a ρ (algebraMap (PadicAlgCl p) F
          ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ H.v a ρ z :=
      fun n hn => by
        rw [hWitness]
        exact Finset.le_sup (f := fun n =>
          H.v a ρ (algebraMap (PadicAlgCl p) F
            ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)))
          (Polynomial.mem_support_iff.mpr hn)
    have hzρ : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ≤ H.v a ρ z := by
      have := hle 1 (by simp [hρ])
      simpa using this
    have hc1 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
      by_cases hc : c = 0
      · subst hc
        simp
      · have hlt : H.v a ρ (algebraMap (PadicAlgCl p) F c) < H.v a ρ z := by
          rcases lt_max_iff.mp hAdm2.2.2.2 with h | h
          · have ha0 : a ≠ 0 := by
              rintro rfl
              rw [norm_zero] at h
              exact absurd h (not_lt.mpr (norm_nonneg _))
            have hza : H.v a ρ (algebraMap (PadicAlgCl p) F a) ≤ H.v a ρ z := by
              have := hle 0 (by simp [Polynomial.coeff_C, ha0])
              simpa [Polynomial.coeff_C] using this
            exact (frame_val_lt_of_norm_lt p H a ρ h).trans_le hza
          · exact (frame_val_lt_of_norm_lt p H a ρ h).trans_le hzρ
        rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
        exact hlt
    refine valuation_aeval_div_le_one p (H.v a ρ) (frame_val_le_one_of_norm_le_one p H a ρ)
      ![z, algebraMap (PadicAlgCl p) F c / z, η] 0
      (fun i => by simp) (fun i => ?_) A B hA hB ?_
    · fin_cases i
      · simpa using hLt
      · simpa using hc1
      · simpa using hF.small a ρ hAdm2
    · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      exact frame_val_eq_one_of_norm_eq_one p H a ρ hB0
  · obtain ⟨hP, reduction_main2⟩ := H.place a ha
    obtain ⟨e, he, huAux2⟩ := hF.value a ha
    have hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      fun t _ => by
      by_cases ht : t = 0
      · rw [ht, map_zero, map_zero]
        exact zero_le
      · exact (place_scalar_eq_one2 p hP ht).le
    have hza : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := lt_one_of_dim_zero_order_one2 (hP.1 _) reduction_main2
    have hca : ‖c / a‖ < 1 := by
      rcases ha.2 with h | h
      · rw [h, zero_div, norm_zero]
        exact zero_lt_one
      · have : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) h
        rw [norm_div, div_lt_one this]
        exact h
    have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
        algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
      rcases ha.2 with h | h
      · subst h
        simp
      · have ha0 : a ≠ 0 := by
          rintro rfl
          rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg _))
        have hua : H.u a (algebraMap (PadicAlgCl p) F a) = 1 := place_scalar_eq_one2 p hP ha0
        have huZ : H.u a z = 1 := by
          rw [(H.u a).map_eq_of_sub_lt (x := algebraMap (PadicAlgCl p) F a) (y := z)
            (by rw [hua]; exact hza), hua]
        have hZero : z ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [huZ]; exact one_ne_zero)
        have hI0 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
        have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
            algebraMap (PadicAlgCl p) F c * (algebraMap (PadicAlgCl p) F a - z) /
              (z * algebraMap (PadicAlgCl p) F a) := by
          rw [map_div₀]
          field_simp
        rw [e, map_div₀, map_mul, map_mul, huZ, hua, one_mul, div_one, Valuation.map_sub_swap]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw c (le_of_lt (lt_trans h ha.1)))) hza
    refine valuation_aeval_div_le_one p (H.u a) hw ![z, algebraMap (PadicAlgCl p) F c / z, η] ![a, c / a, e]
      (fun i => ?_)
      (fun i => ?_) A B hA hB (place_scalar_eq_one2 p hP (eval_ne_zero_of_unit_constant p H ![a, c / a, e]
        (fun i => ?_) B hB hB0))
    · fin_cases i
      exacts [ha.1.le, hca.le, he.le]
    · fin_cases i
      exacts [hza, hcz, huAux2]
    · fin_cases i
      exacts [ha.1, hca, he]

theorem eq_lex_dim_of_order_zero (γ : Γ) (h0 : γ ≠ 0) (reduction_main2 : secondaryOrder γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : ((x : Γ) ≠ 0) := h0
  simp only [secondaryOrder, size2, dite_eq_right hx, WithZero.unzero_coe, neg_eq_zero] at reduction_main2 ⊢
  rw [← reduction_main2]
  rfl

theorem compare_dim_of_order_zero (γ γ' : Γ) (h0 : γ ≠ 0) (hAtZero : γ' ≠ 0) (reduction_main2 : secondaryOrder γ = 0) (hOrderCoord : secondaryOrder γ' = 0) :
    (size2 γ < size2 γ' → γ < γ') ∧ (size2 γ ≤ size2 γ' → γ ≤ γ') := by
  have e := eq_lex_dim_of_order_zero γ h0 reduction_main2
  have e' := eq_lex_dim_of_order_zero γ' hAtZero hOrderCoord
  constructor
  · intro h
    calc γ = _ := e
      _ < ((Multiplicative.ofAdd (toLex (size2 γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr
          (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)))
      _ = γ' := e'.symm
  · intro h
    calc γ = _ := e
      _ ≤ ((Multiplicative.ofAdd (toLex (size2 γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr
          (Prod.Lex.toLex_le_toLex.mpr (h.lt_or_eq.imp id fun h' => ⟨h', le_rfl⟩)))
      _ = γ' := e'.symm

theorem frame_val_compare_scalars (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ : PadicAlgCl p) {t t' : PadicAlgCl p} (ht' : t' ≠ 0) :
    (‖t‖ < ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) < H.v a ρ (algebraMap (PadicAlgCl p) F t'))
    ∧ (‖t‖ ≤ ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t')) := by
  have hNonzero : ∀ s : PadicAlgCl p, s ≠ 0 → H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by
    intro s hs h
    exact hs ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp
      ((Valuation.zero_iff _).mp h))
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero]
    have := hNonzero t' ht'
    exact ⟨fun _ => zero_lt_iff.mpr this, fun _ => zero_le⟩
  have hc := compare_dim_of_order_zero _ _ (hNonzero t ht) (hNonzero t' ht') (H.real a ρ _) (H.real a ρ _)
  rw [H.norm, H.norm] at hc
  exact ⟨fun h => hc.1 (Real.log_lt_log (norm_pos_iff.mpr ht) h),
    fun h => hc.2 (Real.log_le_log (norm_pos_iff.mpr ht) h)⟩

theorem aeval_lt_one_of_constant_zero {F Γ₀ : Type} [Field F] [LinearOrderedCommMonoidWithZero Γ₀]
    {R : Type} [CommRing R] [Algebra R F] (v : Valuation F Γ₀) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (Q : MvPolynomial (Fin 3) R)
    (hQ : ∀ m, v (algebraMap R F (Q.coeff m)) ≤ 1) (h0 : Q.coeff 0 = 0) :
    v (MvPolynomial.aeval x Q) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt (lt_of_le_of_lt zero_le (hx 0)).ne' fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm0 (Finsupp.ext fun i => by simp [hc i])
  rw [v.map_mul, map_prod v]
  have hP : ∏ i, v (x i ^ m i) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : v (x j ^ m j) < 1 := by
      rw [v.map_pow]; exact pow_lt_one₀ zero_le (hx j) hj
    have h2 : ∏ i ∈ Finset.univ.erase j, v (x i ^ m i) ≤ 1 :=
      Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
    calc v (x j ^ m j) * ∏ i ∈ Finset.univ.erase j, v (x i ^ m i)
        ≤ v (x j ^ m j) * 1 := mul_le_mul_right h2 _
      _ < 1 := by rw [mul_one]; exact h1
  calc v (algebraMap R F (Q.coeff m)) * ∏ i, v (x i ^ m i) ≤ 1 * ∏ i, v (x i ^ m i) :=
        mul_le_mul_left (hQ m) _
    _ < 1 := by rw [one_mul]; exact hP

theorem inv_mem_frame_of_val_eq_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) (h1 : H.v a ρ s = 1) :
    s⁻¹ ∈ compare_of_coordinate_dependence z c η := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  set v := H.v a ρ with hWitness
  obtain ⟨A, B, hA1, hB1, hB0, rfl⟩ := hs
  set x : Fin 3 → F := ![z, ι c / z, η] with hx
  have hAux2 : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have hv1 : v (ι 1) = 1 := by rw [map_one, map_one]
  have hint : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (ι t) ≤ 1 := fun t ht => by
    rw [← hv1]; exact (frame_val_compare_scalars p H a ρ hAux2).2 (by rw [norm_one]; exact ht)
  have hOff2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (ι t) < 1 := fun t ht => by
    rw [← hv1]; exact (frame_val_compare_scalars p H a ρ hAux2).1 (by rw [norm_one]; exact ht)
  obtain ⟨hIn, hRhoPos, hRhoIneq, hExpFactor⟩ := hA
  have hA7 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]; exact zero_lt_one
  set P : (PadicAlgCl p)[X] := Polynomial.C ρ * Polynomial.X + Polynomial.C a with hP
  have hPz : aeval ((z - ι a) / ι ρ) P = z := by
    have : ι ρ ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hRhoPos
    simp only [hP, map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hg := H.coneMetricMatrix a ρ ⟨hIn, hRhoPos, hRhoIneq, hExpFactor⟩ P
  rw [hPz] at hg
  have hCoeffBound : ∀ n, P.coeff n = (if n = 1 then ρ else 0) + (if n = 0 then a else 0) := by
    intro n
    simp only [hP, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  have hLt : v z < 1 := by
    rw [hg]
    have hbot : (⊥ : Γ) < 1 := by
      rw [show (⊥ : Γ) = 0 from rfl]; exact zero_lt_one
    refine (Finset.sup_lt_iff hbot).mpr fun n _ => hOff2 _ ?_
    · rw [hCoeffBound]
      split_ifs <;> simp_all
  have hRhoBound17 : v (ι ρ) ≤ v z := by
    rw [hg]
    have h1 : (1 : ℕ) ∈ P.support := by
      rw [Polynomial.mem_support_iff, hCoeffBound]; simpa using hRhoPos
    have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h1
    simpa [hCoeffBound] using this
  have hcz : v (ι c) < v z := by
    rcases lt_max_iff.mp hExpFactor with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg _))
      have hValMem : v (ι a) ≤ v z := by
        rw [hg]
        have h0 : (0 : ℕ) ∈ P.support := by
          rw [Polynomial.mem_support_iff, hCoeffBound]; simpa using ha0
        have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h0
        simpa [hCoeffBound] using this
      exact lt_of_lt_of_le ((frame_val_compare_scalars p H a ρ ha0).1 h) hValMem
    · exact lt_of_lt_of_le ((frame_val_compare_scalars p H a ρ hRhoPos).1 h) hRhoBound17
  have hzpos : 0 < v z := lt_of_le_of_lt zero_le hcz
  have hxs : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    · exact hLt
    · show v (ι c / z) < 1
      rw [map_div₀]
      exact (div_lt_one₀ hzpos).mpr hcz
    · exact hF.small a ρ ⟨hIn, hRhoPos, hRhoIneq, hExpFactor⟩
  have hsplit : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖Q.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x Q = ι (Q.coeff 0) + MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))
      ∧ v (MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))) < 1 := by
    intro Q hQ
    refine ⟨by rw [map_sub, MvPolynomial.aeval_C]; ring, ?_⟩
    refine aeval_lt_one_of_constant_zero v x hxs _ (fun m => hint _ ?_) (by simp)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simpa using hQ m
  obtain ⟨eB, hB⟩ := hsplit B hB1
  obtain ⟨eA, hA⟩ := hsplit A hA1
  have hFactor9 : B.coeff 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hB0; exact zero_ne_one hB0
  have hBEq5 : v (ι (B.coeff 0)) = 1 := by
    rw [← hv1]
    exact le_antisymm ((frame_val_compare_scalars p H a ρ hAux2).2 (by rw [hB0, norm_one]))
      ((frame_val_compare_scalars p H a ρ hFactor9).2 (by rw [hB0, norm_one]))
  have hBMem : v (MvPolynomial.aeval x B) = 1 := by
    rw [eB, v.map_add_eq_of_lt_left (by rw [hBEq5]; exact hB), hBEq5]
  have hEvalBNeZero3 : MvPolynomial.aeval x B ≠ 0 := by
    intro h; rw [h, map_zero] at hBMem; exact zero_ne_one hBMem
  have hNonneg : ‖A.coeff 0‖ = 1 := by
    refine le_antisymm (hA1 0) (not_lt.mp fun hlt => ?_)
    have hvAux7 : v (MvPolynomial.aeval x A) < 1 := by
      rw [eA]; exact v.map_add_lt (hOff2 _ hlt) hA
    rw [map_div₀, hBMem, div_one] at h1
    exact absurd h1 hvAux7.ne
  refine ⟨B, A, hB1, hA1, hNonneg, ?_⟩
  rw [inv_div]

theorem eq_one_of_dim_order_zero9 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold size2 at hl
  unfold secondaryOrder at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have hx : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext hl (by omega)
  have : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    rw [hx]; rfl
  rw [this]; rfl

theorem lt_one_of_dim_zero_order_pos5 {γ : Γ} (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold size2 at hl
  unfold secondaryOrder at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd x < Multiplicative.toAdd (1 : Multiplicative (ℝ ×ₗ ℤ))
  rw [toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨hl, by show _ < (0 : ℤ); omega⟩

theorem place_nonzero_scalar_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {s : PadicAlgCl p} (hs : s ≠ 0) :
    u (algebraMap (PadicAlgCl p) F s) = 1 :=
  eq_one_of_dim_order_zero9 (by simpa using hs) (hu.1 _) (hu.2 s)

theorem place_aeval_le_one4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) (S : (PadicAlgCl p)[X]) :
    u (aeval z S) ≤ 1 := by
  have hc : ∀ s : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F s) ≤ 1 := fun s => by
    by_cases hs : s = 0
    · simp [hs]
    · exact (place_nonzero_scalar_eq_one hu hs).le
  have hLt : u z ≤ 1 := by
    have : z = (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a := by ring
    rw [this]
    exact (u.map_add _ _).trans (max_le hz.le (hc a))
  rw [aeval_eq_sum_range]
  refine u.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hLt i)

theorem place_aeval_eq_one_of_eval_ne_zero2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) {R : (PadicAlgCl p)[X]} (hR : R.eval a ≠ 0) :
    u (aeval z R) = 1 := by
  have hd : X - C a ∣ R - C (R.eval a) := by
    rw [dvd_iff_isRoot]; simp
  obtain ⟨S, hS⟩ := hd
  have e := congrArg (aeval z) hS
  simp only [map_sub, map_mul, aeval_X, aeval_C] at e
  rw [← place_nonzero_scalar_eq_one hu hR]
  apply Valuation.map_eq_of_sub_lt
  rw [e, place_nonzero_scalar_eq_one hu hR, map_mul]
  calc u (z - algebraMap (PadicAlgCl p) F a) * u (aeval z S)
      ≤ u (z - algebraMap (PadicAlgCl p) F a) := mul_le_of_le_one_right' (place_aeval_le_one4 hu hz S)
    _ < 1 := hz

theorem finite_supported_nonzero_orders (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η g : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hg : g ≠ 0) : {a | InOpenDiscOrAnnulus c a ∧ secondaryOrder (H.u a g) ≠ 0}.Finite := by
  obtain ⟨P, Q, -, homogeneous_eq_span_variable_pow⟩ := H.split g hg
  refine (P * Q).roots.toFinset.finite_toSet.subset ?_
  rintro a ⟨ha, reduction_main2⟩
  obtain ⟨hLabelBound, hLt⟩ := H.place a ha
  have hz : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 :=
    lt_one_of_dim_zero_order_pos5 (hLabelBound.1 _) (by rw [hLt]; norm_num)
  obtain ⟨t, ht, hut⟩ := homogeneous_eq_span_variable_pow a ha
  have htLower : (1 + t : PadicAlgCl p) ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hh : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← place_nonzero_scalar_eq_one hLabelBound htLower]
    apply Valuation.map_eq_of_sub_lt
    rw [place_nonzero_scalar_eq_one hLabelBound htLower, map_add, map_one, ← sub_sub]
    exact hut
  have hP : aeval z P ≠ 0 := by
    intro h0; rw [h0, div_zero, map_zero] at hh; exact zero_ne_one hh
  have hQ : aeval z Q ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div, map_zero] at hh; exact zero_ne_one hh
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have hQNonneg : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  simp only [Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (mul_ne_zero hP0 hQNonneg), IsRoot.def, eval_mul]
  by_contra hNonzero
  obtain ⟨hPa, hQa⟩ := mul_ne_zero_iff.mp hNonzero
  have hg' : g = g * aeval z Q / aeval z P * aeval z P / aeval z Q := by
    field_simp
  apply reduction_main2
  rw [hg', map_div₀, map_mul, hh, place_aeval_eq_one_of_eval_ne_zero2 hLabelBound hz hPa, place_aeval_eq_one_of_eval_ne_zero2 hLabelBound hz hQa]
  unfold secondaryOrder
  simp
  rfl

def padicUnitBall2 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem eq_one_of_zero_coordinates2 {γ : Γ} (h : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have hx : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by omega)
  have : Multiplicative.toAdd g = toLex (0, 0) := by rw [← toLex_ofLex (Multiplicative.toAdd g), hx]
  exact toAdd_eq_zero.mp this

theorem lt_one_of_nonzero_dim_zero_order_pos {γ : Γ} (h : γ ≠ 0) (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change Multiplicative.toAdd g < toLex ((0 : ℝ), (0 : ℤ))
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem mem_padicUnitBall_iff (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) : x ∈ padicUnitBall2 p ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

theorem norm_eval_sub_constant_lt_one (p : ℕ) [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (padicUnitBall2 p)) :
    ‖MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P -
      ((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simp
  | add P Q hP hQ =>
    refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP hQ))
    simp only [MvPolynomial.eval₂_add, map_add, Subring.coe_add]
    ring
  | mul_X P n hP =>
    have h2 : ‖((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)‖ ≤ 1 :=
      (MvPolynomial.constantCoeff P).2
    have h1 : ‖MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P‖ ≤ 1 := by
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P -
          ((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le hP.le h2)
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.constantCoeff_X,
      mul_zero, ZeroMemClass.coe_zero, sub_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) (hq n)

theorem exists_eval_difference_expansion (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (padicUnitBall2 p)) :
    ∃ P' : Fin 3 → MvPolynomial (Fin 3) (padicUnitBall2 p),
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x P -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P) =
      ∑ i, (x i - algebraMap (PadicAlgCl p) F (q i)) *
        MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x (P' i) ∧
      ∀ i, ‖((MvPolynomial.constantCoeff (P' i) : padicUnitBall2 p) : PadicAlgCl p) -
        ((P.coeff (Finsupp.single i 1) : padicUnitBall2 p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, by simp, fun i => ?_⟩
    have : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, this]
  | add P Q hP hQ =>
    obtain ⟨P', h1, h2⟩ := hP
    obtain ⟨Q', h3, h4⟩ := hQ
    refine ⟨P' + Q', ?_, fun i => ?_⟩
    · simp only [MvPolynomial.eval₂_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        ← h1, ← h3]
      ring
    · refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h2 i) (h4 i)))
      simp only [Pi.add_apply, map_add, MvPolynomial.coeff_add, Subring.coe_add]
      ring
  | mul_X P n hP =>
    obtain ⟨P', h1, h2⟩ := hP
    have hWitness := norm_eval_sub_constant_lt_one p q hq P
    have hEraseSumLe : MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P ∈ padicUnitBall2 p := by
      have h2 : ‖((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)‖ ≤ 1 :=
        (MvPolynomial.constantCoeff P).2
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P -
          ((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le hWitness.le h2)
    refine ⟨fun i => P' i * MvPolynomial.X n +
      if i = n then MvPolynomial.C ⟨_, hEraseSumLe⟩ else 0, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_three] at h1 ⊢
      fin_cases n
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 0) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 1) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 2) * h1
    · by_cases hBounds2 : i = n
      · subst hBounds2
        have hm : Finsupp.single i 1 = 0 + Finsupp.single i 1 := (zero_add _).symm
        rw [hm, MvPolynomial.coeff_mul_X, ← MvPolynomial.constantCoeff_eq]
        simpa using hWitness
      · have hn : n ∉ (Finsupp.single i 1).support := by
          simp [Ne.symm hBounds2]
        simp [MvPolynomial.coeff_mul_X', hBounds2, Ne.symm hBounds2]

theorem valuation_integral_eval_le_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hx : ∀ i, v (x i) ≤ 1) (P : MvPolynomial (Fin 3) (padicUnitBall2 p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x P) ≤
      1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simpa using hc t
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P n hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    exact mul_le_one' hP (hx n)

theorem valuation_eval_difference_lt_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (padicUnitBall2 p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x P -
      algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P)) < 1 := by
  obtain ⟨P', h1, -⟩ := exists_eval_difference_expansion p x q hq P
  have ht : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x (P' i))
      < 1 := fun i => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_integral_eval_le_one p v x hc hx (P' i))) (hxq i)
  rw [h1, Fin.sum_univ_three]
  exact lt_of_le_of_lt (v.map_add _ _)
    (max_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt (ht 0) (ht 1))) (ht 2))

theorem valuation_eval_unit_constant_eq_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (h1 : ∀ t, t ≠ 0 → v (algebraMap (PadicAlgCl p) F t) = 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (padicUnitBall2 p))
    (hP : ‖((MvPolynomial.constantCoeff P : padicUnitBall2 p) : PadicAlgCl p)‖ = 1) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x P) =
      1 := by
  have hWitness := norm_eval_sub_constant_lt_one p q hq P
  have hNonzero : MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hP] at hWitness
    exact lt_irrefl _ hWitness
  have hr := valuation_eval_difference_lt_one p v x q hq hc hx hxq P
  rw [← h1 _ hNonzero] at hr
  rw [← h1 _ hNonzero, ← sub_add_cancel
    (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q P))]
  exact Valuation.map_add_eq_of_lt_right v hr

theorem exists_lift_to_unit_ball (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ A' : MvPolynomial (Fin 3) (padicUnitBall2 p),
      MvPolynomial.map (padicUnitBall2 p).subtype A' = A := by
  have : A ∈ Set.range (MvPolynomial.map (padicUnitBall2 p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    exact ⟨⟨_, hA m⟩, rfl⟩
  exact this

theorem integral_eval_quotient_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (N B : MvPolynomial (Fin 3) (padicUnitBall2 p))
    (hB : ‖((MvPolynomial.constantCoeff B : padicUnitBall2 p) : PadicAlgCl p)‖ = 1) :
    MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] N /
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨MvPolynomial.map (padicUnitBall2 p).subtype N, MvPolynomial.map (padicUnitBall2 p).subtype B,
    fun m => ?_, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (N.coeff m).2
  · rw [MvPolynomial.coeff_map]; exact (B.coeff m).2
  · rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq]; exact hB
  · simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem eliminate_self_referential_term {F : Type} [Field F] (iteratedExponentialAckBound b X Y W explicitTotalBound A1 A2 hFirstFamily pairedRowProduct BinaryField m g : F) (hb : b ≠ 0)
    (hX : X ≠ 0) (hF : 1 - BinaryField ≠ 0) (hA : iteratedExponentialAckBound = X * explicitTotalBound + Y * A1 + W * A2)
    (hW : W = X * hFirstFamily + Y * pairedRowProduct + W * BinaryField) (hMeanBound : m * Y = g * X) :
    iteratedExponentialAckBound / b * m / X = (m * explicitTotalBound * (1 - BinaryField) + g * A1 * (1 - BinaryField) + A2 * (m * hFirstFamily + g * pairedRowProduct)) /
      (b * (1 - BinaryField)) := by
  rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hb hX) (mul_ne_zero hb hF)]
  linear_combination (b * (1 - BinaryField) * m) * hA + (b * m * A2) * hW +
    (b * ((1 - BinaryField) * A1 + A2 * pairedRowProduct)) * hMeanBound

theorem div_supported_factor_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (h0 : H.u a s < 1) :
    s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', rfl⟩ := exists_lift_to_unit_ball p A hA
  obtain ⟨B', rfl⟩ := exists_lift_to_unit_ball p B hB
  obtain ⟨Φ', rfl⟩ := exists_lift_to_unit_ball p Φ hE.int
  obtain ⟨e, he, huAux2⟩ := hF.value a ha
  have hLabelBound := H.place a ha
  have hRoot5 := hE.root
  have hBase4 := hE.one
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h0 hRoot5 ⊢
  rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq] at hB0
  rw [MvPolynomial.coeff_map] at hBase4
  change ‖((MvPolynomial.constantCoeff B' : padicUnitBall2 p) : PadicAlgCl p)‖ = 1 at hB0
  change ‖((Φ'.coeff (Finsupp.single 2 1) : padicUnitBall2 p) : PadicAlgCl p)‖ < 1 at hBase4
  set x : Fin 3 → F := ![z, algebraMap (PadicAlgCl p) F c / z, η] with hx
  set u := H.u a with hu
  have hu1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1 := fun t ht =>
    eq_one_of_zero_coordinates2 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ht)) (hLabelBound.1.1 _)
      (hLabelBound.1.2 t)
  have huc : ∀ t : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hu1 t ht).le
  have hzAux12 : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
    intro h
    have h1 := hLabelBound.2
    rw [h, map_zero] at h1
    simp [secondaryOrder] at h1
  have hza : u (z - algebraMap (PadicAlgCl p) F a) < 1 := by
    have h1 := hLabelBound.2
    exact lt_one_of_nonzero_dim_zero_order_pos ((Valuation.ne_zero_iff u).mpr hzAux12) (hLabelBound.1.1 _) (by rw [h1]; norm_num)
  have hca : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]
      exact h
  set q : Fin 3 → PadicAlgCl p := ![a, c / a, e] with hqBound
  have hq : ∀ i, ‖q i‖ < 1 := by
    intro i
    fin_cases i
    · exact ha.1
    · exact hca
    · exact he
  have hLt : c ≠ 0 → u z = 1 ∧ z ≠ 0 ∧ a ≠ 0 := by
    intro hc
    have ha0 : a ≠ 0 := by
      rintro rfl
      rcases ha.2 with h | h
      · exact hc h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have huZ : u z = 1 := by
      rw [← hu1 a ha0, ← sub_add_cancel z (algebraMap (PadicAlgCl p) F a)]
      exact Valuation.map_add_eq_of_lt_right u (by rw [hu1 a ha0]; exact hza)
    refine ⟨huZ, fun h => ?_, ha0⟩
    rw [h, map_zero] at huZ
    exact zero_ne_one huZ
  have hy1 : u (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨huZ, hZero, ha0⟩ := hLt hc
      have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
      have h2 : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
          -(algebraMap (PadicAlgCl p) F (c / a)) * (z - algebraMap (PadicAlgCl p) F a) / z := by
        rw [map_div₀]
        field_simp
        ring
      rw [h2, map_div₀, map_mul, Valuation.map_neg, hu1 _ (div_ne_zero hc ha0), huZ]
      simpa using hza
  have hxq : ∀ i, u (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i
    fin_cases i
    · exact hza
    · exact hy1
    · exact huAux2
  have hxLe : ∀ i, u (x i) ≤ 1 := by
    intro i
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (u.map_add _ _).trans (max_le (hxq i).le (huc _))
  have hBAux3 := valuation_eval_unit_constant_eq_one p u x q hq huc hu1 hxLe hxq B' hB0
  have hBNe2 : MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype)
      x B' ≠ 0 := by
    intro h
    rw [h, map_zero] at hBAux3
    exact zero_ne_one hBAux3
  have hAAux2 : u (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype)
      x A') < 1 := by
    rw [map_div₀, hBAux3, div_one] at h0
    exact h0
  have hNonneg : MvPolynomial.eval₂ (padicUnitBall2 p).subtype q A' = 0 := by
    by_contra hNonzero
    have hr := valuation_eval_difference_lt_one p u x q hq huc hxLe hxq A'
    have h2 := u.map_sub
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x A')
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype) x A' -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q A'))
    rw [sub_sub_cancel, hu1 _ hNonzero] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt hAAux2 hr))
  have hx0 : x 0 = z := rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := rfl
  have hx2 : x 2 = η := rfl
  have hqPos2 : q 0 = a := rfl
  have hqLower : q 1 = c / a := rfl
  have hTwoLe7 : q 2 = e := rfl
  obtain ⟨A'', hAbsUpper, -⟩ := exists_eval_difference_expansion p x q hq A'
  rw [hNonneg, map_zero, sub_zero, Fin.sum_univ_three, hx0, hx1, hx2, hqPos2, hqLower, hTwoLe7] at hAbsUpper
  obtain ⟨F', hF', hFc⟩ := exists_eval_difference_expansion p x q hq Φ'
  have hEvalPhiPrime : MvPolynomial.eval₂ (padicUnitBall2 p).subtype q Φ' = e := by
    have hr := valuation_eval_difference_lt_one p u x q hq huc hxLe hxq Φ'
    rw [← hRoot5] at hr
    by_contra hNonzero
    have h2 := u.map_sub (η - algebraMap (PadicAlgCl p) F e)
      (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (padicUnitBall2 p).subtype q Φ'))
    rw [sub_sub_sub_cancel_left, ← map_sub, hu1 _ (sub_ne_zero.mpr hNonzero)] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt huAux2 hr))
  rw [hEvalPhiPrime, ← hRoot5, Fin.sum_univ_three, hx0, hx1, hx2, hqPos2, hqLower, hTwoLe7] at hF'
  have hcBound3 : ‖((MvPolynomial.constantCoeff (F' 2) : padicUnitBall2 p) : PadicAlgCl p)‖ < 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max
      (((MvPolynomial.constantCoeff (F' 2) : padicUnitBall2 p) : PadicAlgCl p) -
        ((Φ'.coeff (Finsupp.single 2 1) : padicUnitBall2 p) : PadicAlgCl p))
      ((Φ'.coeff (Finsupp.single 2 1) : padicUnitBall2 p) : PadicAlgCl p)
    rw [sub_add_cancel] at h3
    exact h3.trans_lt (max_lt (hFc 2) hBase4)
  have hD1 : ‖((MvPolynomial.constantCoeff (1 - F' 2) : padicUnitBall2 p) : PadicAlgCl p)‖ = 1 := by
    have h3 : ‖(1 : PadicAlgCl p) + -((MvPolynomial.constantCoeff (F' 2) : padicUnitBall2 p) :
        PadicAlgCl p)‖ = max ‖(1 : PadicAlgCl p)‖
          ‖-((MvPolynomial.constantCoeff (F' 2) : padicUnitBall2 p) : PadicAlgCl p)‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hcBound3.ne')
    rw [norm_neg, norm_one, max_eq_left hcBound3.le] at h3
    rw [← h3]
    congr 1
    simp [sub_eq_add_neg]
  have hHouseOne3 := valuation_eval_unit_constant_eq_one p u x q hq huc hu1 hxLe hxq (1 - F' 2) hD1
  have hOneSubEval : 1 - MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (padicUnitBall2 p).subtype)
      x (F' 2) ≠ 0 := by
    intro h
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, h, map_zero] at hHouseOne3
    exact zero_ne_one hHouseOne3
  have hDLe : ‖((MvPolynomial.constantCoeff (B' * (1 - F' 2)) : padicUnitBall2 p) : PadicAlgCl p)‖ =
      1 := by
    rw [map_mul, MulMemClass.coe_mul, norm_mul, hB0, hD1, one_mul]
  by_cases hc : c = 0
  · rw [if_pos hc, eliminate_self_referential_term _ _ _ _ _ _ _ _ _ _ _ 1 0 hBNe2 hzAux12 hOneSubEval hAbsUpper hF' (by simp [hc])]
    convert integral_eval_quotient_mem_frame p z η c (A'' 0 * (1 - F' 2) + A'' 2 * F' 0) (B' * (1 - F' 2)) hDLe using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one]
    ring
  · obtain ⟨-, hZero, ha0⟩ := hLt hc
    have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have hMeanBound : z * (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) =
        algebraMap (PadicAlgCl p) F (-(c / a)) * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [map_neg, map_div₀]
      field_simp
      ring
    have hγ : -(c / a) ∈ padicUnitBall2 p := by
      rw [mem_padicUnitBall_iff, norm_neg]
      exact hca.le
    rw [if_neg hc, eliminate_self_referential_term _ _ _ _ _ _ _ _ _ _ _ z _ hBNe2 hzAux12 hOneSubEval hAbsUpper hF' hMeanBound]
    convert integral_eval_quotient_mem_frame p z η c (MvPolynomial.X 0 * A'' 0 * (1 - F' 2) +
      MvPolynomial.C ⟨_, hγ⟩ * A'' 1 * (1 - F' 2) +
      A'' 2 * (MvPolynomial.X 0 * F' 0 + MvPolynomial.C ⟨_, hγ⟩ * F' 1)) (B' * (1 - F' 2)) hDLe
      using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.comp_apply,
      Subring.coe_subtype]
    rfl

theorem one_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (1 : F) ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem one_sub_scalar_mul_X_coeff_bounds (p : ℕ) [Fact p.Prime] (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) :
    (∀ m, ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖
      ≤ 1) ∧
    ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖
      = 1 := by
  have h0 : (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    split_ifs with h1 h2 h2
    · exact absurd (h2.trans h1.symm) h0
    · simp
    · simpa using hr
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    simp [h0]

theorem one_sub_scaled_coord_and_inv_mem (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) (x : F)
    (hx : x = ![z, algebraMap (PadicAlgCl p) F c / z, η] i) :
    1 - algebraMap (PadicAlgCl p) F r * x ∈ compare_of_coordinate_dependence z c η ∧
      (1 - algebraMap (PadicAlgCl p) F r * x)⁻¹ ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨hA, hB⟩ := one_sub_scalar_mul_X_coeff_bounds p r hr i
  have hBase4 : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have hRealization : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (1 - MvPolynomial.C r * MvPolynomial.X i) = 1 - algebraMap (PadicAlgCl p) F r * x := by
    rw [hx]; simp
  refine ⟨⟨_, 1, hA, hBase4, by simp, ?_⟩, ⟨1, _, hBase4, hA, hB, ?_⟩⟩
  · rw [hRealization]; simp
  · rw [hRealization]; simp

theorem monomial_normalization_mul (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {g h : F}
    (hg : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / g ∈ compare_of_coordinate_dependence z c η)
    (hh : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / h ∈ compare_of_coordinate_dependence z c η) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g * h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (g * h) ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨hLowerBound2, m1, h1, hm1, a1, b1⟩ := hg
  obtain ⟨hRLe, rho_inv_mul_rho, h2, hHalfBound, a2, b2⟩ := hh
  refine ⟨hLowerBound2 * hRLe, m1 + rho_inv_mul_rho, mul_ne_zero h1 h2, fun hc => by simp [hm1 hc, hHalfBound hc], ?_, ?_⟩
  · have e : g * h / (algebraMap (PadicAlgCl p) F (hLowerBound2 * hRLe) * z ^ (m1 + rho_inv_mul_rho)) =
        g / (algebraMap (PadicAlgCl p) F hLowerBound2 * z ^ m1) *
          (h / (algebraMap (PadicAlgCl p) F hRLe * z ^ rho_inv_mul_rho)) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact mul_mem_frame p a1 a2
  · have e : algebraMap (PadicAlgCl p) F (hLowerBound2 * hRLe) * z ^ (m1 + rho_inv_mul_rho) / (g * h) =
        algebraMap (PadicAlgCl p) F hLowerBound2 * z ^ m1 / g *
          (algebraMap (PadicAlgCl p) F hRLe * z ^ rho_inv_mul_rho / h) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact mul_mem_frame p b1 b2

theorem monomial_normalization_scalar (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) {κ : PadicAlgCl p} (hκ : κ ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      algebraMap (PadicAlgCl p) F κ / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / algebraMap (PadicAlgCl p) F κ ∈ compare_of_coordinate_dependence z c η := by
  have h : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  refine ⟨κ, 0, hκ, fun _ => rfl, ?_, ?_⟩
  · rw [pow_zero, mul_one, div_self h]; exact one_mem_frame p z η c
  · rw [pow_zero, mul_one, div_self h]; exact one_mem_frame p z η c

theorem monomial_normalization_off_support (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) {b : PadicAlgCl p} (hb : ¬ InOpenDiscOrAnnulus c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (z - algebraMap (PadicAlgCl p) F b) ∈
        compare_of_coordinate_dependence z c η := by
  by_cases h1 : 1 ≤ ‖b‖
  · have hNonneg6 : b ≠ 0 := by rintro rfl; norm_num at h1
    have hι : algebraMap (PadicAlgCl p) F b ≠ 0 := by simpa using hNonneg6
    have hr : ‖b⁻¹‖ ≤ 1 := by   rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
    obtain ⟨u1, hLeMul3⟩ := one_sub_scaled_coord_and_inv_mem p z η c b⁻¹ hr 0 z rfl
    have e : (z - algebraMap    (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F (-b) * z ^ 0) =
        1 - algebraMap (PadicAlgCl p) F b⁻¹ * z := by
      rw [map_neg, pow_zero,    mul_one, map_inv₀]; field_simp; ring
    refine ⟨-b, 0, neg_ne_zero.mpr hNonneg6, fun _ => rfl, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact  hLeMul3
  · have hlt : ‖b‖ < 1 := not_le.mp h1
    have hc : c ≠ 0 ∧ ‖b‖ ≤ ‖c‖ := by
      unfold InOpenDiscOrAnnulus at hb; push Not at hb; exact hb hlt
    have hComparison5 : 0 < ‖c‖ := norm_pos_iff.mpr hc.1
    have hMapC3 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc.1
    have hr : ‖b / c‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hComparison5).mpr hc.2
    obtain ⟨u1, hLeMul3⟩ := one_sub_scaled_coord_and_inv_mem p z η c (b / c) hr 1
      (algebraMap (PadicAlgCl p) F c / z) rfl
    have e : (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F 1 * z ^ 1) =
        1 - algebraMap (PadicAlgCl p) F (b / c) * (algebraMap (PadicAlgCl p) F c / z) := by
      rw [map_one, one_mul, pow_one, map_div₀]; field_simp
    refine ⟨1, 1, one_ne_zero, fun h => absurd h hc.1, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact hLeMul3

theorem monomial_normalization_factor_prod (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) (s : Multiset (PadicAlgCl p))
    (hs : ∀ b ∈ s, ¬ InOpenDiscOrAnnulus c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod /
        (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m /
        (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod ∈ compare_of_coordinate_dependence z c η := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using monomial_normalization_scalar p z η c (κ := 1) one_ne_zero
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact monomial_normalization_mul p (monomial_normalization_off_support p hz (hs b (Multiset.mem_cons_self b s)))
      (ih fun b' hb' => hs b' (Multiset.mem_cons_of_mem hb'))

theorem monomial_normalization_root_free (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ)
    {Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0) (hr : ∀ a, InOpenDiscOrAnnulus c a → Q.eval a ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      aeval z Q / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / aeval z Q ∈ compare_of_coordinate_dependence z c η := by
  have hz : z ≠ 0 := by
    intro h; apply hE.free; exact ⟨X, X_ne_zero, by simp [h]⟩
  have hroots : ∀ b ∈ Q.roots, ¬ InOpenDiscOrAnnulus c b := fun b hb hBounds2 =>
    hr b hBounds2 ((mem_roots hQ).mp hb)
  have ratIntegersEquivInt := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have ev : aeval z Q = algebraMap (PadicAlgCl p) F Q.leadingCoeff *
      (Q.roots.map fun b => z - algebraMap (PadicAlgCl p) F b).prod := by
    conv_lhs => rw [← ratIntegersEquivInt]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro b _; simp
  rw [ev]
  exact monomial_normalization_mul p (monomial_normalization_scalar p z η c (leadingCoeff_ne_zero.mpr hQ))
    (monomial_normalization_factor_prod p hz Q.roots hroots)

theorem scalar_div_z_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : algebraMap (PadicAlgCl p) F c / z ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨MvPolynomial.X 1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem pow_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η t : F} {c : PadicAlgCl p} (ht : t ∈ compare_of_coordinate_dependence z c η) (n : ℕ) : t ^ n ∈ compare_of_coordinate_dependence z c η := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · simp
    · simp
  | succ n ih => rw [pow_succ]; exact mul_mem_frame p ih ht

theorem div_monomial_of_scalar_division (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c)
    (hcont : ∀ (t : F) (μ : PadicAlgCl p), t ∈ compare_of_coordinate_dependence z c η → μ ≠ 0 →
      (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) →
      t / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ compare_of_coordinate_dependence z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  by_cases hc : c = 0
  · have hkReal := hk hc
    subst hkReal
    simp only [pow_zero, mul_one] at hWitness ⊢
    exact hcont s ν hs hν hWitness
  · have hMapC3 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc
    have hNuAux5 : algebraMap (PadicAlgCl p) F ν ≠ 0 := by simpa using hν
    have ht : s * (algebraMap (PadicAlgCl p) F c / z) ^     k ∈ compare_of_coordinate_dependence z c η :=
      mul_mem_frame p hs (pow_mem_frame p (scalar_div_z_mem_frame p z                  η c) k)
    have hμ : ν * c ^ k ≠ 0 := mul_ne_zero hν (pow_ne_zero  _ hc)
    have key := hcont _ _ ht hμ (fun a ρ hA => by
      have h1 := hWitness a ρ hA
      have hzAux2 : H.v a ρ z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      rw [map_mul, map_pow] at h1
      simp only [map_mul, map_pow, map_div₀, div_pow]
      calc H.v a ρ s * (H.v a ρ (algebraMap (PadicAlgCl     p) F c) ^ k / H.v a ρ z ^ k)
          ≤ (H.v a ρ (algebraMap (PadicAlgCl p) F ν) * H.v  a ρ z ^ k) *
            (H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k    / H.v a ρ z ^ k) :=
            by gcongr
        _ = H.v a ρ (algebraMap (PadicAlgCl p) F ν) *
            H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k     := by
            rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hzAux2)])
    convert key using 1
    rw [map_mul, map_pow, div_pow]
    field_simp


namespace div_monomial_mem_of_frame_val_bound

theorem norm_pow_minpoly_degree (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
  have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hn]

theorem exists_subfield_with_norm_gap (p : ℕ) [Fact p.Prime] (T : Finset (PadicAlgCl p)) :
    ∃ (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p), ‖ϖ‖ < 1 ∧ (∀ x ∈ T, x ∈ L) ∧
      ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := by
  classical
  set E := IntermediateField.adjoin ℚ_[p] (T : Set (PadicAlgCl p)) with hEEq
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set N := Module.finrank ℚ_[p] E with hNSpec
  have hN : 0 < N := Module.finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hInv16 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hN
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [Padic.norm_p] at h
    simpa [PadicAlgCl.coe_eq] using h
  have hUniformizer3 : ‖ϖ‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, hϖ, hpn]
  have hOneLeVarpi : ‖ϖ‖ < 1 := by
    by_contra h
    have h1 : 1 ≤ ‖ϖ‖ ^ N := one_le_pow₀ (not_lt.mp h)
    rw [hUniformizer3] at h1
    exact absurd hInv16 (not_lt.mpr h1)
  refine ⟨E.toSubfield, ϖ, hOneLeVarpi, fun x hx => ?_, fun x hx hlt => ?_⟩
  · rw [IntermediateField.mem_toSubfield]
    exact IntermediateField.subset_adjoin _ _ hx
  · rw [IntermediateField.mem_toSubfield] at hx
    have hnN : (minpoly ℚ_[p] x).natDegree ≤ N := by
      have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : E)
      rwa [IntermediateField.minpoly_eq] at h
    have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
    have hc : ‖(minpoly ℚ_[p] x).coeff 0‖ < 1 := by
      rw [← norm_pow_minpoly_degree p x]
      exact pow_lt_one₀ (norm_nonneg _) hlt hn
    have hcp : ‖(minpoly ℚ_[p] x).coeff 0‖ ≤ (p : ℝ)⁻¹ := by
      have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((minpoly ℚ_[p] x).coeff 0) (-1)).mpr
        (by simpa using hc)
      simpa using h
    have hle : ‖x‖ ^ N ≤ ‖ϖ‖ ^ N := by
      calc ‖x‖ ^ N ≤ ‖x‖ ^ (minpoly ℚ_[p] x).natDegree :=
            pow_le_pow_of_le_one (norm_nonneg _) hlt.le hnN
        _ = ‖(minpoly ℚ_[p] x).coeff 0‖ := norm_pow_minpoly_degree p x
        _ ≤ ‖ϖ‖ ^ N := hUniformizer3 ▸ hcp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN.ne').mp hle

theorem norm_prime_eq_inv2 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem exists_norm_between3 (p : ℕ) [Fact p.Prime] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ ρ : PadicAlgCl p, a < ‖ρ‖ ∧ ‖ρ‖ < b := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 < b := lt_of_le_of_lt ha hab
  obtain ⟨c, hac, hc0, hcb⟩ : ∃ c : ℝ, a ≤ c ∧ 0 < c ∧ c < b :=
    ⟨max a (b / 2), le_max_left _ _, lt_max_of_lt_right (by linarith), max_lt hab (by linarith)⟩
  have hr : 1 < b / c := (one_lt_div hc0).2 hcb
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (p : ℝ) hr
  have hNBound : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [pow_zero] at hN
      linarith
    · exact h
  obtain ⟨ρ₀, hBoundAux⟩ := IsAlgClosed.exists_pow_nat_eq ((p : PadicAlgCl p)⁻¹) hNBound
  have hClosed3 : ‖ρ₀‖ ^ N = p := by
    rw [← norm_pow, hBoundAux, norm_inv, norm_prime_eq_inv2, inv_inv]
  have hy1 : 1 < ‖ρ₀‖ := by
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith
  have hyr : ‖ρ₀‖ < b / c := by
    by_contra h
    rw [not_lt] at h
    have : (b / c) ^ N ≤ ‖ρ₀‖ ^ N := pow_le_pow_left₀ (by positivity) h N
    linarith
  have hCoeff3 : c * ‖ρ₀‖ < b := by
    rw [lt_div_iff₀ hc0] at hyr
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hb hy1
  have h1 : ‖ρ₀‖ ^ (n + 1) = ‖ρ₀‖ ^ n * ‖ρ₀‖ := zpow_add_one₀ (by linarith) n
  refine ⟨ρ₀ ^ n, ?_, ?_⟩
  · rw [norm_zpow]
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ n * ‖ρ₀‖ ≤ c * ‖ρ₀‖ :=
      mul_le_mul_of_nonneg_right (h.trans hac) (by linarith)
    linarith
  · rw [norm_zpow]
    exact hn1

theorem eq_lex_dim_zero_of_order_zero2 (γ : Γ) (h0 : γ ≠ 0) (reduction_main2 : secondaryOrder γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by simp [secondaryOrder]
  have h2 : size2 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by simp [size2]
  rw [h1, neg_eq_zero] at reduction_main2
  rw [h2, ← reduction_main2]
  simp

theorem lex_zero_le_iff2 (r s : ℝ) :
    ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex (s, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ r ≤ s := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem frame_val_scalar_eq_lex_log_norm (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ t : PadicAlgCl p) (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) =
      ((Multiplicative.ofAdd (toLex (Real.log ‖t‖, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht)
  rw [eq_lex_dim_zero_of_order_zero2 _ h0 (H.real a ρ _), H.norm]

theorem frame_val_scalar_and_radius_properties (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) :
    (∀ (a ρ s t : PadicAlgCl p), H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖) ∧
    (∀ (a ρ : PadicAlgCl p) (g : F), g ≠ 0 →
      ∃ x : PadicAlgCl p, x ≠ 0 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F x) < H.v a ρ g) ∧
    ∀ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ → H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ρ s t
    by_cases hs : s = 0
    · subst hs
      simp
    by_cases ht : t = 0
    · subst ht
      have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs)
      rw [map_zero, map_zero, norm_zero]
      constructor
      · intro h
        exact absurd (le_zero_iff.mp h) h0
      · intro h
        exact absurd (norm_le_zero_iff.mp h) hs
    rw [frame_val_scalar_eq_lex_log_norm p H a ρ s hs, frame_val_scalar_eq_lex_log_norm p H a ρ t ht, lex_zero_le_iff2,
      Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]
  · intro a ρ g hg
    have h0 : H.v a ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (size2 (H.v a ρ g)))
    have hx' : x ≠ 0 := norm_pos_iff.mp hx0
    refine ⟨x, hx', ?_⟩
    rw [frame_val_scalar_eq_lex_log_norm p H a ρ x hx', eq_lex_dim_zero_of_order_zero2 _ h0 (H.real a ρ g)]
    refine lt_of_le_of_ne ((lex_zero_le_iff2 _ _).mpr ?_) ?_
    · exact ((Real.log_lt_iff_lt_exp hx0).mpr hx).le
    · intro h
      have h' := WithZero.coe_injective h
      have h'' := congrArg (fun m => (ofLex (Multiplicative.toAdd m)).1) h'
      simp only [toAdd_ofAdd, ofLex_toLex] at h''
      exact absurd h'' ((Real.log_lt_iff_lt_exp hx0).mpr hx).ne
  · intro ρ hA
    have hρ : ρ ≠ 0 := hA.2.1
    have hRhoBound2 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
      (map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hρ
    have key := H.coneMetricMatrix 0 ρ hA (C ρ * X)
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X) = z := by
      simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
      exact mul_div_cancel₀ z hRhoBound2
    rw [hz, Polynomial.support_C_mul_X hρ, Finset.sup_singleton, Polynomial.coeff_C_mul_X] at key
    simpa using key

theorem frame_val_aeval_bounds (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η) {a ρ : PadicAlgCl p} (hA : AdmissibleRadius c a ρ) :
    (∀ (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ ‖e‖) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F e)) ∧
    ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) → ‖P.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) = 1 := by
  classical
  obtain ⟨hScalar2, -, -⟩ := frame_val_scalar_and_radius_properties p H
  have hA' := hA
  obtain ⟨hIn, hRhoPos, hRhoIneq, hCLogTLeTheta⟩ := hA'
  set v := H.v a ρ with hvDef
  set ι := algebraMap (PadicAlgCl p) F with iota3
  have hle : ∀ s t : PadicAlgCl p, ‖s‖ ≤ ‖t‖ → v (ι s) ≤ v (ι t) :=
    fun s t h => (hScalar2 a ρ s t).mpr h
  have hlt : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ → v (ι s) < v (ι t) := fun s t h =>
    not_le.mp fun h' => (not_le.mpr h) ((hScalar2 a ρ t s).mp h')
  have hLeOne2 : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → v (ι s) ≤ 1 := by
    intro s h
    have := hle s 1 (by simpa using h)
    simpa using this
  have hStrict3 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → v (ι s) < 1 := by
    intro s h
    have := hlt s 1 (by simpa using h)
    simpa using this
  have hA7 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · simp [h]
  have hRhoLift : ι ρ ≠ 0 := by simpa [iota3] using hRhoPos
  have hZero2 : z = Polynomial.aeval ((z - ι a) / ι ρ)
      (Polynomial.C ρ * Polynomial.X + Polynomial.C a) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    field_simp
    ring
  have hzAux2 : v z = (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support.sup
      fun n => v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) := by
    conv_lhs => rw [hZero2]
    exact H.coneMetricMatrix a ρ hA _
  have hCoeffBound : ∀ n, ‖(Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n‖ < 1 := by
    intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0 <;> first | omega | simp [hRhoIneq, hA7]
  have hLt : v z < 1 := by
    rw [hzAux2]
    exact (Finset.sup_lt_iff (by simp)).mpr fun n _ => hStrict3 _ (hCoeffBound n)
  have hValBound9 : ∀ n ∈ (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support,
      v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ v z := by
    intro n hn
    rw [hzAux2]
    exact Finset.le_sup (f := fun n => v (ι ((Polynomial.C ρ * Polynomial.X +
      Polynomial.C a).coeff n))) hn
  have hCZ2 : v (ι c) < v z := by
    rcases lt_max_iff.mp hCLogTLeTheta with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl
        simp at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have hc0 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 0 = a := by
        simp
      refine lt_of_lt_of_le (hlt c a h) ?_
      have := hValBound9 0 (by rw [Polynomial.mem_support_iff, hc0]; exact ha0)
      rwa [hc0] at this
    · have hc1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 1 = ρ := by
        simp [Polynomial.coeff_C]
      refine lt_of_lt_of_le (hlt c ρ h) ?_
      have := hValBound9 1 (by rw [Polynomial.mem_support_iff, hc1]; exact hRhoPos)
      rwa [hc1] at this
  have hZero : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hCZ2
    exact absurd hCZ2 (not_lt.mpr zero_le)
  have hcz : v (ι c / z) < 1 := by
    by_contra h
    push Not at h
    have h2 : v (ι c / z) * v z = v (ι c) := by
      rw [← map_mul, div_mul_cancel₀ _ hZero]
    have := le_mul_of_one_le_left' (b := v (ι c / z)) (a := v z) h
    rw [h2] at this
    exact absurd hCZ2 (not_lt.mpr this)
  have hη : v η < 1 := hF.small a ρ hA
  set x : Fin 3 → F := ![z, ι c / z, η] with hxDef
  have hx : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    exacts [hLt, hcz, hη]
  have hMonomialLeOne : ∀ d : Fin 3 →₀ ℕ, v (∏ i, x i ^ d i) ≤ 1 := by
    intro d
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i).le _
  have hMonomialLtOne : ∀ d : Fin 3 →₀ ℕ, d ≠ 0 → v (∏ i, x i ^ d i) < 1 := by
    intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    have h1 : v (x i ^ d i) < 1 := by
      rw [map_pow]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hk, pow_succ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx i).le _)) (hx i)
    have h2 : v (∏ j ∈ Finset.univ.erase i, x j ^ d j) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  have heval : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x P =
      ∑ d ∈ P.support, ι (P.coeff d) * ∏ i, x i ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine ⟨fun P e hP => ?_, fun P hP h0 => ?_⟩
  · rw [heval]
    apply Valuation.map_sum_le
    intro d _
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right' (hMonomialLeOne d)) (hle _ _ (hP d))
  · have hsplit : P = MvPolynomial.C (P.coeff 0) + (P - MvPolynomial.C (P.coeff 0)) := by ring
    have hc0 : v (ι (P.coeff 0)) = 1 := by
      apply le_antisymm (hLeOne2 _ h0.le)
      have := hle 1 (P.coeff 0) (by simp [h0])
      simpa using this
    have hRest : v (MvPolynomial.aeval x (P - MvPolynomial.C (P.coeff 0))) < 1 := by
      rw [heval]
      apply Valuation.map_sum_lt _ one_ne_zero
      intro d hd
      have hdNonneg : d ≠ 0 := by
        rintro rfl
        simp at hd
      have hcd : ‖(P - MvPolynomial.C (P.coeff 0)).coeff d‖ ≤ 1 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · exact absurd h.symm hdNonneg
        · simpa using hP d
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hLeOne2 _ hcd)) (hMonomialLtOne d hdNonneg)
    rw [hsplit, map_add, MvPolynomial.aeval_C, Valuation.map_add_eq_of_lt_left]
    · exact hc0
    · rw [hc0]; exact hRest

theorem exists_pow_mul_unit_of_principal_max {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hm : IsLocalRing.maximalIdeal R ≤ Ideal.span {x}) {a : R} (ha : a ≠ 0) :
    ∃ (d : ℕ) (b : R), IsUnit b ∧ a = x ^ d * b := by
  have htop : Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) htop
  have hex : ∃ n, a ∉ Ideal.span {x ^ n} := by
    by_contra hcon
    push Not at hcon
    apply ha
    have hmem : a ∈ ⨅ i, Ideal.span {x} ^ i :=
      Ideal.mem_iInf.mpr fun i => by rw [Ideal.span_singleton_pow]; exact hcon i
    rw [hK] at hmem
    exact Ideal.mem_bot.mp hmem
  have hn : a ∉ Ideal.span {x ^ Nat.find hex} := Nat.find_spec hex
  have hFindNeZero : Nat.find hex ≠ 0 := by
    intro h
    apply hn
    rw [h, pow_zero, Ideal.span_singleton_one]
    trivial
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := Nat.exists_eq_succ_of_ne_zero hFindNeZero
  have hd' : a ∈ Ideal.span {x ^ d} := by
    have hMin2 := Nat.find_min hex (show d < Nat.find hex by omega)
    push Not at hMin2
    exact hMin2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hd'
  refine ⟨d, b, ?_, by rw [← hb, mul_comm]⟩
  by_contra hbu
  have hSizeEq2 : b ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal b).mpr hbu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hm hSizeEq2)
  apply hn
  rw [hd]
  exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← hb, ← hc, pow_succ]; ring⟩

theorem local_factorization_mod_X_one (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} := by
  classical
  set I : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} with hI3
  have hIdealLe2 : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 3)) := by
    rw [hI3, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩ <;> simp [RingHom.mem_ker, MvPolynomial.constantCoeff_eq, h0]
  have hI : ∀ a ∈ I, MvPolynomial.constantCoeff a = 0 := fun a ha => hIdealLe2 ha
  let φ : MvPolynomial (Fin 3) k ⧸ I →+* k := Ideal.Quotient.lift I MvPolynomial.constantCoeff hI
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let f : MvPolynomial (Fin 3) k →+* Localization.AtPrime P :=
    (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have hPMem : ∀ F, Ideal.Quotient.mk I F ∈ P ↔ F.coeff 0 = 0 := by
    intro F
    simp [P, φ, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  have hfm : ∀ F, f F ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔ F.coeff 0 = 0 :=
    fun F => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).trans (hPMem F)
  have hf1 : f (MvPolynomial.X 1) = 0 := by
    have hAuxBound6 : Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, hI3]
      exact Ideal.subset_span (by simp)
    simp only [f, RingHom.comp_apply, hAuxBound6, map_zero]
  have hf2 : f (MvPolynomial.X 2) = f Ψ := by
    have hAuxBound6 : Ideal.Quotient.mk I (MvPolynomial.X 2 - Ψ) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, hI3]
      exact Ideal.subset_span (by simp)
    have h' : f (MvPolynomial.X 2 - Ψ) = 0 := by
      simp only [f, RingHom.comp_apply, hAuxBound6, map_zero]
    rwa [map_sub, sub_eq_zero] at h'
  have hΨ : Ψ ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 ^ 2} := by
    have key : Ψ ∈ Ideal.span ((fun s => MvPolynomial.monomial s (1 : k)) ''
        {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 2}) := by
      rw [MvPolynomial.mem_ideal_span_monomial_image]
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hm0 : m ≠ 0 := by rintro rfl; exact hm h0
      have hHalfBound : m ≠ Finsupp.single 2 1 := by rintro rfl; exact hm h2
      by_cases a0 : m 0 = 0
      · by_cases a1 : m 1 = 0
        · refine ⟨Finsupp.single 2 2, by simp, ?_⟩
          have hImageEq13 : m = Finsupp.single 2 (m 2) := by
            ext i
            fin_cases i <;> simp [a0, a1]
          have hNeZero : m 2 ≠ 0 := by
            intro h
            apply hm0
            rw [hImageEq13, h, Finsupp.single_zero]
          have hne1 : m 2 ≠ 1 := by
            intro h
            apply hHalfBound
            rw [hImageEq13, h]
          rw [Finsupp.single_le_iff]
          omega
        · refine ⟨Finsupp.single 1 1, by simp, ?_⟩
          rw [Finsupp.single_le_iff]
          omega
      · refine ⟨Finsupp.single 0 1, by simp, ?_⟩
        rw [Finsupp.single_le_iff]
        omega
    convert key using 2
    rw [MvPolynomial.X_pow_eq_monomial]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  obtain ⟨a, z, hz, hza⟩ := Ideal.mem_span_insert.mp hΨ
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hz
  have hXZero5 : f (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have hXTwoMem : f (MvPolynomial.X 2) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have hx2 : f (MvPolynomial.X 2) ∈ Ideal.span {f (MvPolynomial.X 0)} := by
    have e : f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) =
        f a * f (MvPolynomial.X 0) := by
      have h' := hf2
      rw [hza, ← hbc] at h'
      simp only [map_add, map_mul, map_pow, hf1] at h'
      linear_combination h'
    have hu : IsUnit (1 - f (MvPolynomial.X 2) * f c) := by
      by_contra hn
      have h1 : 1 - f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      have h2' : f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        Ideal.mul_mem_right _ _ hXTwoMem
      exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ h1 h2'))
    obtain ⟨u, hu'⟩ := hu
    refine Ideal.mem_span_singleton'.mpr ⟨f a * ↑u⁻¹, ?_⟩
    calc f a * ↑u⁻¹ * f (MvPolynomial.X 0)
        = f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) * ↑u⁻¹ := by rw [e]; ring
      _ = f (MvPolynomial.X 2) := by rw [← hu', mul_assoc, Units.mul_inv, mul_one]
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime P) ≤
      Ideal.span {f (MvPolynomial.X 0)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro y hy
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hF : F ∈ Ideal.span (MvPolynomial.X '' Set.univ) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m hLeading2
      have hF0 := (hPMem F).mp hy
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.mp hLeading2) hF0
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hm0 (Finsupp.ext hh)
      exact ⟨i, trivial, hi⟩
    have hle : Ideal.span (MvPolynomial.X '' Set.univ) ≤
        (Ideal.span {f (MvPolynomial.X 0)}).comap f := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      fin_cases i
      · exact Ideal.subset_span rfl
      · show f (MvPolynomial.X 1) ∈ _
        rw [hf1]
        exact zero_mem _
      · exact hx2
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mp (hle hF))
  by_cases hA : f A = 0
  · left
    obtain ⟨⟨s, hs⟩, hsA⟩ :=
      (IsLocalization.map_eq_zero_iff P.primeCompl _ (Ideal.Quotient.mk I A)).mp hA
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨h, fun hAtZero => hs ((hPMem h).mpr hAtZero), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_comm]
    exact hsA
  · right
    obtain ⟨d, b, hbu, hb⟩ := exists_pow_mul_unit_of_principal_max hXZero5 hm hA
    obtain ⟨⟨y, s⟩, hBoundE2⟩ := IsLocalization.mk'_surjective P.primeCompl b
    dsimp only at hBoundE2
    rw [← hBoundE2] at hbu hb
    have hy := (IsLocalization.AtPrime.isUnit_mk'_iff _ P y s).mp hbu
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h', hh'⟩ := Ideal.Quotient.mk_surjective (s : MvPolynomial (Fin 3) k ⧸ I)
    have e : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A * s) =
        algebraMap _ (Localization.AtPrime P)
          (Ideal.Quotient.mk I (MvPolynomial.X 0 ^ d * g)) := by
      have hb' : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A) =
          f (MvPolynomial.X 0) ^ d * IsLocalization.mk' _ (Ideal.Quotient.mk I g) s := hb
      rw [map_mul, hb', mul_assoc, IsLocalization.mk'_spec]
      simp only [f, RingHom.comp_apply, map_mul, map_pow]
    obtain ⟨⟨c', hc'⟩, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp e
    obtain ⟨h'', rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hs' : h'.coeff 0 ≠ 0 := fun hAtZero => s.2 (by rw [← hh']; exact (hPMem h').mpr hAtZero)
    have hg' : g.coeff 0 ≠ 0 := fun hAtZero => hy ((hPMem g).mpr hAtZero)
    have hcAux2 : h''.coeff 0 ≠ 0 := fun hAtZero => hc' ((hPMem h'').mpr hAtZero)
    refine ⟨d, h' * h'', g * h'', ?_, ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hs' hcAux2
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hg' hcAux2
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← hh'] at hc
      simp only [map_sub, map_mul, map_pow] at hc ⊢
      linear_combination hc

theorem local_factorization_mod_X_zero (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  set σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1 with hσ
  have hSigma : σ 0 = 1 := by rw [hσ]; exact Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := by rw [hσ]; exact Equiv.swap_apply_right 0 1
  have hσ2 : σ 2 = 2 := by rw [hσ]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hInvol4 : ∀ i, σ (σ i) = i := by intro i; rw [hσ]; exact Equiv.swap_apply_self 0 1 i
  have hr : ∀ q : MvPolynomial (Fin 3) k,
      MvPolynomial.rename σ (MvPolynomial.rename σ q) = q := by
    intro q
    rw [MvPolynomial.rename_rename]
    have auxiliaryBlockCompatibility : (⇑σ ∘ ⇑σ) = id := funext hInvol4
    rw [auxiliaryBlockCompatibility, MvPolynomial.rename_id_apply]
  have hc : ∀ q : MvPolynomial (Fin 3) k, (MvPolynomial.rename σ q).coeff 0 = q.coeff 0 := by
    intro q
    rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
      MvPolynomial.constantCoeff_eq]
  have hSqrtLe4 : (MvPolynomial.rename σ Ψ).coeff (Finsupp.single 2 1) = 0 := by
    have key := MvPolynomial.coeff_rename_mapDomain σ σ.injective Ψ (Finsupp.single 2 1)
    rw [Finsupp.mapDomain_single, hσ2] at key
    rw [key, h2]
  have hI : ∀ x : MvPolynomial (Fin 3) k,
      x ∈ Ideal.span {MvPolynomial.X 2 - MvPolynomial.rename σ Ψ, MvPolynomial.X 1} →
      MvPolynomial.rename σ x ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
    intro x hx
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx
    rw [Ideal.mem_span_pair]
    refine ⟨MvPolynomial.rename σ a, MvPolynomial.rename σ b, ?_⟩
    rw [← hab, map_add, map_mul, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
      hσ2, hσ1, hr]
  rcases local_factorization_mod_X_one k (MvPolynomial.rename σ Ψ) (MvPolynomial.rename σ A) (by rw [hc, h0]) hSqrtLe4
    with ⟨h, hh, hA⟩ | ⟨d, h, g, hh, hg, hA⟩
  · left
    refine ⟨MvPolynomial.rename σ h, by rw [hc]; exact hh, ?_⟩
    have := hI _ hA
    rwa [map_mul, hr] at this
  · right
    refine ⟨d, MvPolynomial.rename σ h, MvPolynomial.rename σ g, by rw [hc]; exact hh,
      by rw [hc]; exact hg, ?_⟩
    have := hI _ hA
    rwa [map_sub, map_mul, map_mul, map_pow, MvPolynomial.rename_X, hSigma, hr] at this

theorem local_factorization_branch_cases (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0 * MvPolynomial.X 1}) ∨
    (∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  rcases local_factorization_mod_X_one k Ψ A h0 h2 with ⟨h1, hLower, hA⟩ | hSumBound
  swap
  · exact Or.inr (Or.inl hSumBound)
  obtain ⟨hSqLeCube, hNPos4, hMN⟩ := Ideal.mem_span_pair.1 hA
  rcases local_factorization_mod_X_zero k Ψ hNPos4 h0 h2 with ⟨h2', hhAux, hN⟩ | ⟨e, h2', g, hhAux, hg, hN⟩
  · obtain ⟨M2, N2, hSpanEq23⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inl ⟨h1 * h2', ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hLower hhAux
    · rw [Ideal.mem_span_pair]
      refine ⟨hSqLeCube * h2' + MvPolynomial.X 1 * M2, N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * hSpanEq23
  · obtain ⟨M2, N2, hSpanEq23⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inr (Or.inr ⟨e + 1, h1 * h2', g, ?_, hg, ?_⟩)
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hLower hhAux
    · rw [Ideal.mem_span_pair]
      refine ⟨hSqLeCube * h2' + MvPolynomial.X 1 * M2, MvPolynomial.X 1 * N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * hSpanEq23

def subfieldUnitBall (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]
    exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem mem_subfieldUnitBall_iff (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : PadicAlgCl p) : x ∈ subfieldUnitBall p L ↔ x ∈ L ∧ ‖x‖ ≤ 1 := Iff.rfl

def subfieldOpenBallIdeal (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Ideal (subfieldUnitBall p L) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    show ‖((a : PadicAlgCl p) + (b : PadicAlgCl p))‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : subfieldUnitBall p L) : PadicAlgCl p)‖ < 1
    simp
  smul_mem' := fun c x hx => by
    show ‖((c : PadicAlgCl p) * (x : PadicAlgCl p))‖ < 1
    rw [norm_mul]
    calc ‖(c : PadicAlgCl p)‖ * ‖(x : PadicAlgCl p)‖ ≤ 1 * ‖(x : PadicAlgCl p)‖ :=
          mul_le_mul_of_nonneg_right ((mem_subfieldUnitBall_iff p L _).1 c.2).2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_subfieldOpenBallIdeal_iff (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : subfieldUnitBall p L) :
    x ∈ subfieldOpenBallIdeal p L ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem subfieldOpenBallIdeal_isMaximal (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    (subfieldOpenBallIdeal p L).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · rw [mem_subfieldOpenBallIdeal_iff] at h
    simp at h
  · rw [mem_subfieldOpenBallIdeal_iff, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 :=
      le_antisymm ((mem_subfieldUnitBall_iff p L _).1 x.2).2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : subfieldUnitBall p L := ⟨(x : PadicAlgCl p)⁻¹,
      (mem_subfieldUnitBall_iff p L _).2 ⟨L.inv_mem ((mem_subfieldUnitBall_iff p L _).1 x.2).1,
        by rw [norm_inv, hx1, inv_one]⟩⟩
    have hyx : (1 : subfieldUnitBall p L) = y * x :=
      Subtype.ext (by simp [y, inv_mul_cancel₀ hx0])
    rw [hyx]
    exact J.mul_mem_left y hxJ

theorem exists_subfield_residue_map (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    ∃ (O : Subring (PadicAlgCl p)) (k : Type) (_ : Field k) (r : O →+* k),
      (∀ x : PadicAlgCl p, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧ Function.Surjective r ∧
      ∀ x : O, r x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have := subfieldOpenBallIdeal_isMaximal p L
  exact ⟨subfieldUnitBall p L, _ ⧸ subfieldOpenBallIdeal p L, Ideal.Quotient.field _,
    Ideal.Quotient.mk _, mem_subfieldUnitBall_iff p L, Ideal.Quotient.mk_surjective,
    fun x => (Ideal.Quotient.eq_zero_iff_mem).trans (mem_subfieldOpenBallIdeal_iff p L x)⟩

theorem exists_padic_subring_poly_lift (p : ℕ) [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  have hr : A ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hA n⟩, rfl⟩
  exact hr

theorem lift_factorization_mod_X_one (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W := by
  obtain ⟨O, k, _, r, hO, hr, hr0⟩ := exists_subfield_residue_map p L
  obtain ⟨A', rfl⟩ := exists_padic_subring_poly_lift p O A fun m => (hO _).2 (hA m)
  obtain ⟨Φ', rfl⟩ := exists_padic_subring_poly_lift p O Φ fun m => (hO _).2 (hΦ m)
  have hc : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m = ((P.coeff m : O) : PadicAlgCl p) := by
    intro P m
    rw [MvPolynomial.coeff_map]
    rfl
  have hI : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m ∈ L ∧
        ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
    intro P m
    rw [hc]
    exact (hO _).1 (P.coeff m).2
  have hUpper : ∀ (P : MvPolynomial (Fin 3) O) m, (MvPolynomial.map r P).coeff m = 0 →
      ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
    intro P m hP
    rw [hc]
    rw [MvPolynomial.coeff_map] at hP
    exact (hr0 _).1 hP
  have hunit : ∀ (P : MvPolynomial (Fin 3) O), (MvPolynomial.map r P).coeff 0 ≠ 0 →
      ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
    intro P hP
    refine le_antisymm (hI P 0).2 (not_lt.mp fun hlt => hP ?_)
    rw [hc] at hlt
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hlt
  have hz : ∀ m, ‖(MvPolynomial.map O.subtype Φ').coeff m‖ < 1 →
      (MvPolynomial.map r Φ').coeff m = 0 := by
    intro m hm
    rw [hc] at hm
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hm
  rcases local_factorization_mod_X_one k (MvPolynomial.map r Φ') (MvPolynomial.map r A') (hz 0 h0) (hz _ h2) with
    ⟨hb, hNonneg6, hmem⟩ | ⟨d, hb, gb, hNonneg6, hBAux15, hmem⟩
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O :=
      A' * h' - (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' = (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inl ⟨MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype M',
      MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W', hI h', hunit h' hNonneg6, hI N',
      fun m => ⟨(hI W' m).1, hUpper W' m (by simp [hW])⟩, ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, MvPolynomial.map_X] at this
    exact this
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective r hr gb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O := A' * h' - MvPolynomial.X 0 ^ d * g' -
      (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, map_pow, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' - MvPolynomial.X 0 ^ d * g' =
        (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inr ⟨d, MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype g',
      MvPolynomial.map O.subtype M', MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W',
      fun m => (hI h' m).2, hunit h' hNonneg6, fun m => (hI g' m).2, hunit g' hBAux15,
      fun m => (hI N' m).2, fun m => hUpper W' m (by simp [hW]), ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.map_X] at this
    exact this

theorem exists_subring_poly_lift {K : Type} [CommRing K] (O : Subring K) (P : MvPolynomial (Fin 3) K)
    (hP : ∀ m, P.coeff m ∈ O) : ∃ Q : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype Q = P := by
  have h : P ∈ Set.range (MvPolynomial.map O.subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, hQ⟩

theorem lift_ideal_relation_with_remainder {R k : Type} [CommRing R] [Field k] (r : R →+* k)
    (hr : Function.Surjective r) (mat2 psiPoly T S : MvPolynomial (Fin 3) R)
    (hb gb : MvPolynomial (Fin 3) k)
    (hmem : MvPolynomial.map r mat2 * hb - MvPolynomial.map r T * gb ∈
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.map r psiPoly, MvPolynomial.map r S}) :
    ∃ ho go polynomialGrowthLiftSubring AnalyticDiscComparisons Wo : MvPolynomial (Fin 3) R, MvPolynomial.map r ho = hb ∧
      MvPolynomial.map r go = gb ∧ MvPolynomial.map r Wo = 0 ∧
      mat2 * ho - T * go = (MvPolynomial.X 2 - psiPoly) * polynomialGrowthLiftSubring + S * AnalyticDiscComparisons + Wo := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨ho, hLocalBound23⟩ := MvPolynomial.map_surjective r hr hb
  obtain ⟨go, hValuationEq⟩ := MvPolynomial.map_surjective r hr gb
  obtain ⟨polynomialGrowthLiftSubring, hZero4⟩ := MvPolynomial.map_surjective r hr a
  obtain ⟨AnalyticDiscComparisons, hOpenInter⟩ := MvPolynomial.map_surjective r hr b
  refine ⟨ho, go, polynomialGrowthLiftSubring, AnalyticDiscComparisons, mat2 * ho - T * go - (MvPolynomial.X 2 - psiPoly) * polynomialGrowthLiftSubring - S * AnalyticDiscComparisons, hLocalBound23, hValuationEq,
    ?_, by ring⟩
  simp only [map_sub, map_mul, MvPolynomial.map_X, hLocalBound23, hValuationEq, hZero4, hOpenInter]
  linear_combination -hab

theorem subtype_coeff_mem_and_norm_le_one {K : Type} [Field K] [Norm K] {L : Subfield K} {O : Subring K}
    (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) (P : MvPolynomial (Fin 3) O) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (hO _).1 (P.coeff m).2

theorem norm_coeff_lt_one_of_reduction_zero {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (hKer : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : MvPolynomial.map r P = 0) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
  have h := congrArg (fun Q => Q.coeff m) hP
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h
  rw [MvPolynomial.coeff_map]
  exact ⟨((hO _).1 (P.coeff m).2).1, (hKer _).1 h⟩

theorem norm_constant_of_reduction_ne_zero {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (hKer : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : (MvPolynomial.map r P).coeff 0 ≠ 0) : ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
  refine le_antisymm (subtype_coeff_mem_and_norm_le_one hO P 0).2 (not_lt.mp fun hlt => hP ?_)
  rw [MvPolynomial.coeff_map] at hlt ⊢
  exact (hKer _).2 hlt

theorem lift_branch_factorization_cases (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * MvPolynomial.X 1 * N + W) ∨
    (∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W := by
  obtain ⟨O, k, _, r, hO, hsurj, hKer⟩ := exists_subfield_residue_map p L
  obtain ⟨mat2, hAOpen⟩ := exists_subring_poly_lift O A fun m => (hO _).2 (hA m)
  obtain ⟨psiPoly, hPsi13⟩ := exists_subring_poly_lift O Φ fun m => (hO _).2 (hΦ m)
  have hReductionBound : ∀ m, ‖Φ.coeff m‖ < 1 → (MvPolynomial.map r psiPoly).coeff m = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_map]
    refine (hKer _).2 ?_
    have h := congrArg (fun Q => Q.coeff m) hPsi13
    simp only [MvPolynomial.coeff_map] at h
    rw [← h] at hm
    exact hm
  rcases local_factorization_branch_cases k (MvPolynomial.map r psiPoly) (MvPolynomial.map r mat2) (hReductionBound 0 h0)
      (hReductionBound _ h2) with ⟨hb, hNonneg6, hmem⟩ | ⟨d, hb, gb, hNonneg6, hBAux15, hmem⟩ | ⟨d, hb, gb, hNonneg6, hBAux15, hmem⟩
  · obtain ⟨ho, go, polynomialGrowthLiftSubring, AnalyticDiscComparisons, Wo, hLocalBound23, -, hOpenW, hrel⟩ :=
      lift_ideal_relation_with_remainder r hsurj mat2 psiPoly 0 (MvPolynomial.X 0 * MvPolynomial.X 1) hb 0
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, MvPolynomial.map_X, hAOpen, hPsi13, zero_mul,
      sub_zero] at e
    refine Or.inl ⟨_, _, _, _, subtype_coeff_mem_and_norm_le_one hO ho, norm_constant_of_reduction_ne_zero hO hKer ho
      (by rw [hLocalBound23]; exact hNonneg6), subtype_coeff_mem_and_norm_le_one hO AnalyticDiscComparisons, norm_coeff_lt_one_of_reduction_zero hO hKer Wo hOpenW, e⟩
  · obtain ⟨ho, go, polynomialGrowthLiftSubring, AnalyticDiscComparisons, Wo, hLocalBound23, hValuationEq, hOpenW, hrel⟩ :=
      lift_ideal_relation_with_remainder r hsurj mat2 psiPoly (MvPolynomial.X 0 ^ d) (MvPolynomial.X 1) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, hAOpen, hPsi13] at e
    exact Or.inr (Or.inl ⟨d, _, _, _, _, _, fun m => (subtype_coeff_mem_and_norm_le_one hO ho m).2,
      norm_constant_of_reduction_ne_zero hO hKer ho (by rw [hLocalBound23]; exact hNonneg6),
      fun m => (subtype_coeff_mem_and_norm_le_one hO go m).2,
      norm_constant_of_reduction_ne_zero hO hKer go (by rw [hValuationEq]; exact hBAux15),
      fun m => (subtype_coeff_mem_and_norm_le_one hO AnalyticDiscComparisons m).2, fun m => (norm_coeff_lt_one_of_reduction_zero hO hKer Wo hOpenW m).2, e⟩)
  · obtain ⟨ho, go, polynomialGrowthLiftSubring, AnalyticDiscComparisons, Wo, hLocalBound23, hValuationEq, hOpenW, hrel⟩ :=
      lift_ideal_relation_with_remainder r hsurj mat2 psiPoly (MvPolynomial.X 1 ^ d) (MvPolynomial.X 0) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, hAOpen, hPsi13] at e
    exact Or.inr (Or.inr ⟨d, _, _, _, _, _, fun m => (subtype_coeff_mem_and_norm_le_one hO ho m).2,
      norm_constant_of_reduction_ne_zero hO hKer ho (by rw [hLocalBound23]; exact hNonneg6),
      fun m => (subtype_coeff_mem_and_norm_le_one hO go m).2,
      norm_constant_of_reduction_ne_zero hO hKer go (by rw [hValuationEq]; exact hBAux15),
      fun m => (subtype_coeff_mem_and_norm_le_one hO AnalyticDiscComparisons m).2, fun m => (norm_coeff_lt_one_of_reduction_zero hO hKer Wo hOpenW m).2, e⟩)

theorem norm_le_of_outer_branch_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (hhNonneg2 : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) {γ μ : PadicAlgCl p}
    (hWitness : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact (not_lt.mpr (norm_nonneg μ)) hlt
  have hGammaPos3 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  obtain ⟨e, he1, heAux5⟩ : ∃ e : PadicAlgCl p, ‖e‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖e‖ := by
    rcases W.support.eq_empty_or_nonempty with hs | hs
    · refine ⟨0, by simp, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · simp [hm]
      · have hm' := MvPolynomial.mem_support_iff.mpr hm
        simp [hs] at hm'
    · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) hs
      refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · rw [hm, norm_zero]; exact norm_nonneg _
      · exact hm0 m (MvPolynomial.mem_support_iff.mpr hm)
  have hMBound : 0 ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_left (norm_nonneg c)
  have hM1 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < 1 :=
    max_lt hE.thin (max_lt he1 ((div_lt_one hGammaPos3).mpr hlt))
  obtain ⟨ρ, hRho7, hRhoIneq⟩ := exists_norm_between3 p (Real.rpow_nonneg hMBound (((d + 1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_lt_one hMBound hM1 (by positivity))
  have hRhoPos : 0 ≤ ‖ρ‖ := norm_nonneg ρ
  have hRhoPow : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < ‖ρ‖ ^ (d + 1) := by
    have hp := pow_lt_pow_left₀ hRho7 (Real.rpow_nonneg hMBound _) (Nat.succ_ne_zero d)
    rwa [Real.rpow_inv_natCast_pow hMBound (Nat.succ_ne_zero d)] at hp
  have hRhoDiff : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ ^ d := pow_le_pow_of_le_one hRhoPos hRhoIneq.le (Nat.le_succ d)
  have hRhoBound6 : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ := pow_le_of_le_one hRhoPos hRhoIneq.le (Nat.succ_ne_zero d)
  have hcM : ‖c‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_left _ _
  have hSmallBound3 : ‖e‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_right (le_max_left _ _)
  have hMuAux4 : ‖μ‖ / ‖γ‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) :=
    le_max_of_le_right (le_max_right _ _)
  have hRhoPos2 : 0 < ‖ρ‖ := by linarith
  have hRhoNeZero2 : ρ ≠ 0 := norm_pos_iff.mp hRhoPos2
  have hA : AdmissibleRadius c 0 ρ := by
    unfold AdmissibleRadius
    exact ⟨Or.inr rfl, hRhoNeZero2, hRhoIneq, by rw [norm_zero, max_eq_right hRhoPos]; linarith⟩
  obtain ⟨hcmp, -, hValNe⟩ := frame_val_scalar_and_radius_properties p H
  obtain ⟨hBounded3, huAux⟩ := frame_val_aeval_bounds p hE H hF hA
  have hlt' : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ →
      H.v 0 ρ (algebraMap (PadicAlgCl p) F s) < H.v 0 ρ (algebraMap (PadicAlgCl p) F t) :=
    fun s t hst => not_le.mp fun hle => absurd ((hcmp 0 ρ t s).mp hle) (not_le.mpr hst)
  obtain ⟨ev, hRealization⟩ : ∃ ev : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] F,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] = ev := ⟨_, rfl⟩
  simp only [hRealization] at hBounded3 huAux hWitness
  have hRoot5 : ev Φ = η := by rw [← hRealization]; exact hE.root.symm
  have hXZero : ev (MvPolynomial.X 0) = z := by rw [← hRealization]; simp
  have hX1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by rw [← hRealization]; simp
  have hX2 : ev (MvPolynomial.X 2) = η := by rw [← hRealization]; simp
  have key : ev A * ev h = z ^ d * ev g +
      (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) := by
    have hr := congrArg ev hrel
    simp only [map_sub, map_mul, map_add, map_pow, hXZero, hX1, hX2, hRoot5, sub_self, zero_mul,
      zero_add] at hr
    linear_combination hr
  have hValH : H.v 0 ρ (ev h) = 1 := huAux h hh hhNonneg2
  have hValG : H.v 0 ρ (ev g) = 1 := huAux g hg hg0
  have hV5 : H.v 0 ρ (ev N) ≤ 1 := by
    have hb := hBounded3 N 1 (fun m => by simpa using hN m)
    simpa using hb
  have hW2 : H.v 0 ρ (ev W) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F e) := hBounded3 W e heAux5
  have hzAux2 := hValNe ρ hA
  have hT : H.v 0 ρ (z ^ d * ev g) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    rw [Valuation.map_mul, hValG, mul_one, Valuation.map_pow, hzAux2, map_pow, Valuation.map_pow]
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * H.v 0 ρ (ev N) := by
          rw [Valuation.map_mul, Valuation.map_div, hzAux2, map_div₀, Valuation.map_div]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * 1 := by gcongr
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) := mul_one _
      _ < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := hlt' _ _ (by
          rw [norm_div, norm_pow, div_lt_iff₀ hRhoPos2, ← pow_succ]; linarith)
  have hSqBound : H.v 0 ρ (ev W) < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) :=
    lt_of_le_of_lt hW2 (hlt' _ _ (by rw [norm_pow]; linarith))
  have hy : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) <
      H.v 0 ρ (z ^ d * ev g) := by
    rw [hT]; exact Valuation.map_add_lt _ hR1 hSqBound
  have hAv : H.v 0 ρ (ev A) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    have hk := congrArg (H.v 0 ρ) key
    rw [Valuation.map_mul, hValH, mul_one, Valuation.map_add_eq_of_lt_left _ hy, hT] at hk
    exact hk
  have hfin := hWitness ρ hA
  rw [Valuation.map_mul, hAv, ← Valuation.map_mul, ← map_mul] at hfin
  have hn := (hcmp 0 ρ _ _).mp hfin
  rw [norm_mul, norm_pow] at hn
  have hq : ‖μ‖ / ‖γ‖ < ‖ρ‖ ^ d := by linarith
  rw [div_lt_iff₀ hGammaPos3] at hq
  linarith

theorem exists_small_uniform_coeff_bound (p : ℕ) [Fact p.Prime] (W : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hW : ∀ m, ‖W.coeff m‖ < 1) : ∃ w : PadicAlgCl p, ‖w‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖w‖ := by
  rcases W.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, by simp, fun m => ?_⟩
    have : W.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff, h]
      simp
    simp [this]
  · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) h
    refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
    by_cases hm : m ∈ W.support
    · exact hm0 m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _

theorem exists_radius_with_ratio_pow_bounds (p : ℕ) [Fact p.Prime] {x u : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hu : u < 1) (d : ℕ) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ ‖ρ‖ < (x / ‖ρ‖) ^ d ∧ u < (x / ‖ρ‖) ^ d := by
  set u' := max u ((1 + x) / 2) with hUPrime3
  have hu' : u' < 1 := max_lt hu (by linarith)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hGapLe : 0 < x * (1 - u') / (d + 1) := div_pos (mul_pos hx (by linarith)) hd
  obtain ⟨ρ, h1, h2⟩ := exists_norm_between3 p hx.le
    (lt_min (by linarith : x < (1 + x) / 2) (by linarith : x < x + x * (1 - u') / (d + 1)))
  set r := ‖ρ‖ with hrDef2
  have hr : 0 < r := lt_trans hx h1
  have hb1 : r < (1 + x) / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hb2 : r < x + x * (1 - u') / (d + 1) := lt_of_lt_of_le h2 (min_le_right _ _)
  have hb2' : (r - x) * (d + 1) < x * (1 - u') := by
    have : r - x < x * (1 - u') / (d + 1) := by linarith
    exact (lt_div_iff₀ hd).mp this
  have hxr : x / r ≤ 1 := (div_le_one hr).mpr h1.le
  have hDivNonneg3 : 0 ≤ x / r := div_nonneg hx.le hr.le
  have one_add_pow_le := one_add_mul_le_pow (a := x / r - 1) (by linarith) d
  rw [add_sub_cancel] at one_add_pow_le
  have hAux : u' < 1 + (d : ℝ) * (x / r - 1) := by
    have e1 : (d : ℝ) * (x / r - 1) = -((d : ℝ) * (r - x) / r) := by
      field_simp
      ring
    rw [e1]
    have e2 : (d : ℝ) * (r - x) / r < 1 - u' := by
      rw [div_lt_iff₀ hr]
      have hdNonneg : (0 : ℝ) ≤ d := by positivity
      have hrx : 0 ≤ r - x := by linarith
      nlinarith
    linarith
  have hLeOne2 : (1 + x) / 2 ≤ u' := le_max_right _ _
  have hMapLe : u ≤ u' := le_max_left _ _
  refine ⟨ρ, h1, by linarith, ?_, ?_⟩ <;> linarith

theorem norm_le_of_inner_branch_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η) (hc : c ≠ 0)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (hhNonneg2 : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W) {γ μ : PadicAlgCl p}
    (hWitness : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hγ : 0 < ‖γ‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨w, hw1, hwW⟩ := exists_small_uniform_coeff_bound p W hW
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨ρ, hRhoIneq, hRhoEstimate, hRhoBound16, hFourthAux2⟩ := exists_radius_with_ratio_pow_bounds p (u := max ‖w‖ (‖μ‖ / ‖γ‖)) hcpos
    hE.thin (max_lt hw1 ((div_lt_one hγ).mpr hlt)) d
  have hAdm2 : AdmissibleRadius c 0 ρ := by
    refine ⟨Or.inr rfl, ?_, hRhoEstimate, ?_⟩
    · rintro rfl
      rw [norm_zero] at hRhoIneq
      linarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact hRhoIneq
  obtain ⟨hScalar2, -, hRadius8⟩ := frame_val_scalar_and_radius_properties p H
  obtain ⟨hEvalBound9, hEvalStrictBound⟩ := frame_val_aeval_bounds p hE H hF hAdm2
  set ι := algebraMap (PadicAlgCl p) F with hι
  set e := MvPolynomial.aeval (R := PadicAlgCl p) ![z, ι c / z, η] with he
  set V := H.v 0 ρ with hV
  have hz : V z = V (ι ρ) := hRadius8 ρ hAdm2
  have hRealization : e A * e h = (ι c / z) ^ d * e g + (z * e N + e W) := by
    have h1 := congrArg e hrel
    have hXZero : e (MvPolynomial.X 0) = z := by simp [he]
    have hX1 : e (MvPolynomial.X 1) = ι c / z := by simp [he]
    have hX2 : e (MvPolynomial.X 2) = η := by simp [he]
    have hΦ : e Φ = η := hE.root.symm
    simp only [map_sub, map_mul, map_add, map_pow, hXZero, hX1, hX2, hΦ, sub_self, zero_mul,
      zero_add] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ring
  have hValH : V (e h) = 1 := hEvalStrictBound h hh hhNonneg2
  have hValG : V (e g) = 1 := hEvalStrictBound g hg hg0
  have hV5 : V (e N) ≤ 1 := by
    have := hEvalBound9 N 1 (by simpa using hN)
    simpa using this
  have hW2 : V (e W) ≤ V (ι w) := hEvalBound9 W w hwW
  set q : PadicAlgCl p := (c / ρ) ^ d with hq
  have hnq : ‖q‖ = (‖c‖ / ‖ρ‖) ^ d := by rw [hq, norm_pow, norm_div]
  have hvAux : V ((ι c / z) ^ d) = V (ι q) := by
    rw [map_pow, map_div₀, hz, hq]
    simp only [map_pow, map_div₀]
  have hlt' : ∀ s : PadicAlgCl p, ‖s‖ < ‖q‖ → V (ι s) < V (ι q) := fun s hs =>
    lt_of_not_ge fun h' => (not_le.mpr hs) ((hScalar2 0 ρ q s).mp h')
  have hUpper : V (z * e N + e W) < V (ι q) := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V z * V (e N) ≤ V z * 1 := by gcongr
        _ = V (ι ρ) := by rw [mul_one, hz]
        _ < V (ι q) := hlt' ρ (by rw [hnq]; exact hRhoBound16)
    · exact lt_of_le_of_lt hW2 (hlt' w (by rw [hnq]; exact lt_of_le_of_lt (le_max_left _ _) hFourthAux2))
  have hPowLe : V ((ι c / z) ^ d * e g) = V (ι q) := by rw [map_mul, hValG, mul_one, hvAux]
  have hA : V (e A) = V (ι q) := by
    have := congrArg V hRealization
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hPowLe]; exact hUpper), hPowLe, map_mul, hValH,
      mul_one] at this
    exact this
  have h2 := hWitness ρ hAdm2
  rw [map_mul, hA, ← map_mul, ← map_mul] at h2
  have h3 := (hScalar2 0 ρ (γ * q) μ).mp h2
  rw [norm_mul, hnq] at h3
  have h4 : ‖μ‖ / ‖γ‖ < (‖c‖ / ‖ρ‖) ^ d := lt_of_le_of_lt (le_max_right _ _) hFourthAux2
  rw [div_lt_iff₀ hγ] at h4
  linarith

theorem zero_mem_frame (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (0 : F) ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
  · intro m; simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem div_scalar_mem_of_subfield_norm_gap (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p) (hϖ : ‖ϖ‖ < 1)
    (hdisc : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖) (hcLarge : c ∈ L) (hRootSpec5 : ∀ m, Φ.coeff m ∈ L)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hAL : ∀ m, A.coeff m ∈ L) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) {μ : PadicAlgCl p} (hμ : μ ≠ 0)
    (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤
      H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  set ev := MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap (PadicAlgCl p) F c / z, η]
    with hRealization
  have e0 : ev (MvPolynomial.X 0) = z := by simp [hRealization]
  have e1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by simp [hRealization]
  have e2 : ev (MvPolynomial.X 2) = η := by simp [hRealization]
  have hPhiEq : ev Φ = η := hE.root.symm
  obtain ⟨hRhoPositive, hRhoPos⟩ := FrameNormalization.exists_admissible_radius_at_zero p c hE.thin
  obtain ⟨hScalar2, hScalarBound, -⟩ := frame_val_scalar_and_radius_properties p H
  have hBMem : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (ev P) = 1 :=
    fun P h1 h0 a ρ hA => (frame_val_aeval_bounds p hE H hF hA).2 P h1 h0
  have hinv : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → (ev P)⁻¹ ∈ compare_of_coordinate_dependence z c η := by
    intro P h1 h0
    refine ⟨1, P, ?_, h1, h0, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · rw [map_one, one_div]
  have hNonzero : ∀ g : F, H.v 0 hRhoPositive g = 1 → g ≠ 0 := by
    intro g hg h0
    rw [h0, map_zero] at hg
    exact zero_ne_one hg
  set t := ev A / ev B with htDef2
  by_cases hPos12 : t = 0
  · rw [hPos12, zero_div]; exact zero_mem_frame p z η c
  obtain ⟨x0, hx0, hxEval⟩ := hScalarBound 0 hRhoPositive t hPos12
  have key : ∀ n : ℕ, ∀ (γ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)) (w : F),
      γ ∈ L → (∀ m, A'.coeff m ∈ L ∧ ‖A'.coeff m‖ ≤ 1) → w⁻¹ ∈ compare_of_coordinate_dependence z c η →
      (∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ w = 1) → t = algebraMap (PadicAlgCl p) F γ * ev A' / w →
      ‖γ * ϖ ^ n‖ < ‖x0‖ → t / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η := by
    intro n
    induction n with
    | zero =>
      intro γ A' w hγ hA' hw hvw hSlotAdd hn
      exfalso
      have hA1 := (frame_val_aeval_bounds p hE H hF hRhoPos).1 A' 1 (fun m => by simpa using (hA' m).2)
      simp only [map_one] at hA1
      have hγx : H.v 0 hRhoPositive (algebraMap (PadicAlgCl p) F γ) ≤
          H.v 0 hRhoPositive (algebraMap (PadicAlgCl p) F x0) :=
        (hScalar2 0 hRhoPositive γ x0).2 (by simpa using hn.le)
      have h1 : H.v 0 hRhoPositive t ≤ H.v 0 hRhoPositive (algebraMap (PadicAlgCl p) F x0) := by
        rw [hSlotAdd, map_div₀, hvw 0 hRhoPositive hRhoPos, div_one, map_mul]
        calc H.v 0 hRhoPositive (algebraMap (PadicAlgCl p) F γ) * H.v 0 hRhoPositive (ev A')
            ≤ H.v 0 hRhoPositive (algebraMap (PadicAlgCl p) F γ) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact hγx
      exact absurd hxEval (not_lt.mpr h1)
    | succ n ih =>
      intro γ A' w hγ hA' hw hvw hSlotAdd hn
      have hw0 : w ≠ 0 := hNonzero w (hvw 0 hRhoPositive hRhoPos)
      have hPhiAux : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1 := fun m => ⟨hRootSpec5 m, hE.int m⟩
      have hProductAux15 : algebraMap (PadicAlgCl p) F γ * ev A' = t * w := by
        rw [hSlotAdd]; field_simp
      have hv' : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ *
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A') ≤
          H.v 0 ρ (algebraMap (PadicAlgCl p) F μ) := by
        intro ρ hA
        change H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * ev A') ≤ _
        rw [hProductAux15, map_mul, hvw 0 ρ hA, mul_one]
        exact hWitness 0 ρ hA
      have fin : ‖γ‖ ≤ ‖μ‖ → t / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η := by
        intro hGammaCast
        have hmem : ev (MvPolynomial.C (γ / μ) * A') ∈ compare_of_coordinate_dependence z c η := by
          refine ⟨MvPolynomial.C (γ / μ) * A', 1, ?_, ?_, ?_, ?_⟩
          · intro m
            rw [MvPolynomial.coeff_C_mul, norm_mul, norm_div]
            have h1 : ‖γ‖ / ‖μ‖ ≤ 1 := div_le_one_of_le₀ hGammaCast (norm_nonneg _)
            calc ‖γ‖ / ‖μ‖ * ‖A'.coeff m‖ ≤ 1 * 1 :=
                mul_le_mul h1 (hA' m).2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
          · simp
          · rw [map_one, div_one]
        convert FrameNormalization.mul_mem_frame p hmem hw using 1
        have hMapMuNeZero : algebraMap (PadicAlgCl p) F μ ≠ 0 := by simpa using hμ
        rw [hSlotAdd, map_mul, MvPolynomial.aeval_C, map_div₀]
        field_simp
      have zc : ∀ h N' : MvPolynomial (Fin 3) (PadicAlgCl p),
          (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) → ‖h.coeff 0‖ = 1 →
          (∀ m, N'.coeff m ∈ L ∧ ‖N'.coeff m‖ < 1) → ev A' * ev h = ev N' →
          t / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η := by
        intro h N' hh hhNonneg2 hN' hrel
        have hValH := hBMem h (fun m => (hh m).2) hhNonneg2
        have hEvalH5 : ev h ≠ 0 := hNonzero _ (hValH 0 hRhoPositive hRhoPos)
        have hNBound : N' ≠ 0 := by
          rintro rfl
          rw [map_zero, mul_eq_zero] at hrel
          rcases hrel with h1 | h1
          · exact hPos12 (by rw [hSlotAdd, h1, mul_zero, zero_div])
          · exact hEvalH5 h1
        have hsupp : N'.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
        obtain ⟨m0, hm0, hmax⟩ := N'.support.exists_max_image (fun m => ‖N'.coeff m‖) hsupp
        set e := N'.coeff m0 with heDef
        have he0 : e ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
        have hle : ∀ m, ‖N'.coeff m‖ ≤ ‖e‖ := by
          intro m
          by_cases hm : m ∈ N'.support
          · exact hmax m hm
          · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact norm_nonneg _
        have hNormELe : ‖e‖ ≤ ‖ϖ‖ := hdisc e (hN' m0).1 (hN' m0).2
        have hAbsUpper : ∀ m, (MvPolynomial.C e⁻¹ * N').coeff m ∈ L ∧
            ‖(MvPolynomial.C e⁻¹ * N').coeff m‖ ≤ 1 := by
          intro m
          rw [MvPolynomial.coeff_C_mul]
          refine ⟨L.mul_mem (L.inv_mem (hN' m0).1) (hN' m).1, ?_⟩
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he0), mul_one]
          exact hle m
        have hNe : ev N' = algebraMap (PadicAlgCl p) F e * ev (MvPolynomial.C e⁻¹ * N') := by
          rw [map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ he0,
            map_one, one_mul]
        refine ih (γ * e) (MvPolynomial.C e⁻¹ * N') (w * ev h) (L.mul_mem hγ (hN' m0).1) hAbsUpper
          ?_ ?_ ?_ ?_
        · rw [mul_inv]; exact FrameNormalization.mul_mem_frame p hw (hinv h (fun m => (hh m).2) hhNonneg2)
        · intro a ρ hA; rw [map_mul, hvw a ρ hA, hValH a ρ hA, mul_one]
        · rw [hSlotAdd, map_mul, div_eq_div_iff hw0 (mul_ne_zero hw0 hEvalH5)]
          calc algebraMap (PadicAlgCl p) F γ * ev A' * (w * ev h)
              = algebraMap (PadicAlgCl p) F γ * (ev A' * ev h) * w := by ring
            _ = _ := by rw [hrel, hNe]; ring
        · calc ‖γ * e * ϖ ^ n‖ = ‖γ‖ * ‖e‖ * ‖ϖ‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
            _ ≤ ‖γ‖ * ‖ϖ‖ * ‖ϖ‖ ^ n := by gcongr
            _ = ‖γ * ϖ ^ (n + 1)‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
            _ < ‖x0‖ := hn
      by_cases hc : c = 0
      · rcases lift_factorization_mod_X_one p L Φ A' hPhiAux hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, hhNonneg2, hN, hW, hrel⟩ | ⟨d, h, g, M, N, W, hh, hhNonneg2, hg, hg0, hN, hW, hrel⟩
        · refine zc h W hh hhNonneg2 hW ?_
          have h1 := congrArg ev hrel
          rw [hc, map_zero, zero_div] at e1
          simp only [map_add, map_mul, map_sub, e1, e2, hPhiEq, sub_self, zero_mul, zero_add] at h1
          exact h1
        · exact fin (norm_le_of_outer_branch_bound p hE H hF hh hhNonneg2 hg hg0 hN hW hrel hv')
      · rcases lift_branch_factorization_cases p L Φ A' hPhiAux hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, hhNonneg2, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, hhNonneg2, hg, hg0, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, hhNonneg2, hg, hg0, hN, hW, hrel⟩
        · refine zc h (MvPolynomial.C c * N + W) hh hhNonneg2 ?_ ?_
          · intro m
            rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
            refine ⟨L.add_mem (L.mul_mem hcLarge (hN m).1) (hW m).1, ?_⟩
            have hLeading : ‖c * N.coeff m‖ < 1 := by
              rw [norm_mul]
              exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hN m).2) hE.thin
            exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hLeading (hW m).2)
          · have h1 := congrArg ev hrel
            simp only [map_add, map_mul, map_sub, e0, e1, e2, hPhiEq, sub_self, zero_mul,
              zero_add] at h1
            rw [h1, map_add, map_mul, MvPolynomial.aeval_C]
            congr 1
            field_simp
        · exact fin (norm_le_of_outer_branch_bound p hE H hF hh hhNonneg2 hg hg0 hN hW hrel hv')
        · exact fin (norm_le_of_inner_branch_bound p hE H hF hc hh hhNonneg2 hg hg0 hN hW hrel hv')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx0) hϖ
  refine key n 1 A (ev B) L.one_mem (fun m => ⟨hAL m, hA m⟩) (hinv B hB hB0) (hBMem B hB hB0)
    ?_ ?_
  · rw [map_one, one_mul]
  · rw [one_mul, norm_pow]; exact hn

end div_monomial_mem_of_frame_val_bound

theorem div_scalar_mem_of_frame_val_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η) (t : F) (μ : PadicAlgCl p)
    (ht : t ∈ compare_of_coordinate_dependence z c η) (hμ : μ ≠ 0)
    (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    t / algebraMap (PadicAlgCl p) F μ ∈ compare_of_coordinate_dependence z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ht
  obtain ⟨L, ϖ, hϖ, hT, hdisc⟩ :=
    div_monomial_mem_of_frame_val_bound.exists_subfield_with_norm_gap p (insert c (A.support.image A.coeff ∪ Φ.support.image Φ.coeff))
  have hmem : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m ∈ P.support, P.coeff m ∈ L) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · exact hP m hm
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      exact L.zero_mem
  exact div_monomial_mem_of_frame_val_bound.div_scalar_mem_of_subfield_norm_gap p hE H hF L ϖ hϖ hdisc (hT c (Finset.mem_insert_self _ _))
    (hmem Φ fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))))
    A B (hmem A fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))) hA hB hB0 hμ hWitness

theorem div_monomial_mem_of_frame_val_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (hWitness : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ compare_of_coordinate_dependence z c η := by
  exact div_monomial_of_scalar_division p hE H
    (fun t μ ht hμ hv' => div_scalar_mem_of_frame_val_bound p hE H hF t μ ht hμ hv') hs hν hk hWitness

theorem compare_one_of_dim_zero {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) :
    (secondaryOrder γ = 0 → γ = 1) ∧ (0 < secondaryOrder γ → γ < 1) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x = Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (ofLex (Multiplicative.toAdd x)).2)) := rfl
  simp only [size2, secondaryOrder, h0, ↓reduceDIte, WithZero.unzero_coe] at hl ⊢
  constructor
  · intro ho
    rw [hx, hl, show (ofLex (Multiplicative.toAdd x)).2 = 0 by omega]
    rfl
  · intro ho
    rw [hx, hl, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp only; omega⟩

theorem supported_place_scalar_and_shift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u a (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨⟨hlg, reduction_main2⟩, h1⟩ := H.place a ha
  refine ⟨fun t ht => (compare_one_of_dim_zero ?_ (hlg _)).1 (reduction_main2 t),
    (compare_one_of_dim_zero ?_ (hlg _)).2 (by omega)⟩
  · rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  · intro h
    rw [h] at h1
    simp [secondaryOrder] at h1

theorem supported_place_aeval_cases {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (R : (PadicAlgCl p)[X]) :
    H.u a (aeval z R) ≤ 1 ∧ (R.eval a = 0 → H.u a (aeval z R) < 1) ∧
      (R.eval a ≠ 0 → H.u a (aeval z R) = 1) := by
  obtain ⟨hc, hza⟩ := supported_place_scalar_and_shift H ha
  have hClosed4 : ∀ t, H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hc t ht).le
  have hLt : H.u a z ≤ 1 := by
    calc H.u a z = H.u a ((z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a) := by
          rw [sub_add_cancel]
      _ ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hza.le (hClosed4 a))
  have hle : ∀ S : (PadicAlgCl p)[X], H.u a (aeval z S) ≤ 1 := fun S => by
    induction S using Polynomial.induction_on' with
    | add S T hS hT => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hS hT)
    | monomial n t =>
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_le_one' (hClosed4 t) (pow_le_one' hLt n)
  have hlt : ∀ S : (PadicAlgCl p)[X],
      H.u a ((z - algebraMap (PadicAlgCl p) F a) * aeval z S) < 1 := fun S => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hza (hle S)
  refine ⟨hle R, fun hr => ?_, fun hr => ?_⟩
  · have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e
    rw [← e]
    exact hlt _
  · have hS : (R - C (R.eval a)).IsRoot a := by simp [IsRoot]
    have e0 := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hS)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e0
    have e : aeval z R = algebraMap (PadicAlgCl p) F (R.eval a) +
        (z - algebraMap (PadicAlgCl p) F a) * aeval z ((R - C (R.eval a)) /ₘ (X - C a)) := by
      rw [e0]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hc _ hr]
    rw [hc _ hr]
    exact hlt _

theorem exists_coprime_aeval_quotient {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : Transcendental K z) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ P' Q' : K[X], IsCoprime P' Q' ∧ P' ≠ 0 ∧ Q' ≠ 0 ∧
      aeval z Q' / aeval z P' = aeval z Q / aeval z P := by
  have hdNonneg : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have hParam3 := EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_left P Q)
  have ratIntegersEquivInt := EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_right P Q)
  have hP' : P / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at hParam3; exact hP hParam3.symm
  have hQ' : Q / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at ratIntegersEquivInt; exact hQ ratIntegersEquivInt.symm
  have ha : aeval z (GCDMonoid.gcd P Q) ≠ 0 := fun h => hdNonneg (transcendental_iff.mp hz _ h)
  refine ⟨_, _, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
  have e1 := congrArg (aeval z) hParam3
  have e2 := congrArg (aeval z) ratIntegersEquivInt
  rw [map_mul] at e1 e2
  rw [← e1, ← e2, mul_div_mul_left _ _ ha]

theorem z_pow_mem_frame {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (n : ℕ) : z ^ n ∈ compare_of_coordinate_dependence z c η := by
  refine ⟨MvPolynomial.X 0 ^ n, 1, fun m => ?_, fun m => ?_, by simp, by simp⟩
  · rw [MvPolynomial.coeff_X_pow]; split_ifs <;> simp
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp

theorem monomial_normalization_of_unit_places (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) (h0 : s ≠ 0) (hu : ∀ a, InOpenDiscOrAnnulus c a → H.u a s = 1) :
    ∃ (ν : PadicAlgCl p) (k m : ℕ), ν ≠ 0 ∧
      s * z ^ k / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ compare_of_coordinate_dependence z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (s * z ^ k) ∈ compare_of_coordinate_dependence z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hZero : z ≠ 0 := by simpa using hz X X_ne_zero
  obtain ⟨ρ, hρ⟩ := exists_admissible_radius_at_zero p c hE.thin
  obtain ⟨P0, hQZero2, hNz2, hu0⟩ := H.split s h0
  have hXZero : s * aeval z hQZero2 / aeval z P0 ≠ 0 := by
    intro h
    have h1 := hNz2 0 ρ hρ
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at h1
    exact lt_irrefl _ h1
  have hP0 : P0 ≠ 0 := by rintro rfl; simp at hXZero
  have hQNonneg : hQZero2 ≠ 0 := by rintro rfl; simp at hXZero
  obtain ⟨P, Q, hPQ, hP, hQ, he⟩ := exists_coprime_aeval_quotient hE.free hP0 hQNonneg
  have hX : s * aeval z Q / aeval z P = s * aeval z hQZero2 / aeval z P0 := by
    rw [mul_div_assoc, mul_div_assoc, he]
  rw [← hX] at hNz2 hu0
  have hEvalAux := hz P hP
  have hZero2 := hz Q hQ
  have hEvalUEq : ∀ a, InOpenDiscOrAnnulus c a → H.u a (aeval z Q) = H.u a (aeval z P) := by
    intro a ha
    obtain ⟨t, ht, h1⟩ := hu0 a ha
    have htLower : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h
      have h2 : t = -1 := by linear_combination h
      rw [h2, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hX1 : H.u a (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (s * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_]
      · exact (supported_place_scalar_and_shift H ha).1 _ htLower
      · rwa [(supported_place_scalar_and_shift H ha).1 _ htLower]
    rw [map_div₀, map_mul, hu a ha, one_mul, div_eq_one_iff_eq] at hX1
    · exact hX1
    · rwa [Ne, Valuation.zero_iff]
  have hRoot5 : ∀ a, InOpenDiscOrAnnulus c a → P.eval a = 0 → Q.eval a = 0 → False := by
    intro a _ hPa hQa
    obtain ⟨A, B, hAB⟩ := hPQ
    have h2 := congrArg (eval a) hAB
    simp [hPa, hQa] at h2
  have hrAux2 : ∀ a, InOpenDiscOrAnnulus c a → P.eval a ≠ 0 := by
    intro a ha hPa
    have h1 := (supported_place_aeval_cases H ha P).2.1 hPa
    rw [← hEvalUEq a ha] at h1
    refine hRoot5 a ha hPa (by_contra fun hQa => ?_)
    rw [(supported_place_aeval_cases H ha Q).2.2 hQa] at h1
    exact lt_irrefl _ h1
  have hQAux7 : ∀ a, InOpenDiscOrAnnulus c a → Q.eval a ≠ 0 := by
    intro a ha hQa
    have h1 := (supported_place_aeval_cases H ha Q).2.1 hQa
    rw [hEvalUEq a ha] at h1
    refine hRoot5 a ha (by_contra fun hPa => ?_) hQa
    rw [(supported_place_aeval_cases H ha P).2.2 hPa] at h1
    exact lt_irrefl _ h1
  obtain ⟨scalar4, hP5, hScalarNeZero3, hmP, hP1, hP2⟩ := monomial_normalization_root_free p hE hP hrAux2
  obtain ⟨nuPrime, mQ, hNuLe5, hQBound2, hQLower, hQBound⟩ := monomial_normalization_root_free p hE hQ hQAux7
  have hNormAux : algebraMap (PadicAlgCl p) F scalar4 * z ^ hP5 ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hScalarNeZero3) (pow_ne_zero _ hZero)
  have hNQ : algebraMap (PadicAlgCl p) F nuPrime * z ^ mQ ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hNuLe5) (pow_ne_zero _ hZero)
  have hν : scalar4 / nuPrime ≠ 0 := div_ne_zero hScalarNeZero3 hNuLe5
  have hN : algebraMap (PadicAlgCl p) F (scalar4 / nuPrime) * z ^ hP5 ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hν) (pow_ne_zero _ hZero)
  have hv1 : ∀ g, g ≠ 0 → g ∈ compare_of_coordinate_dependence z c η → g⁻¹ ∈ compare_of_coordinate_dependence z c η → ∀ a ρ, AdmissibleRadius c a ρ →
      H.v a ρ g = 1 := by
    intro g hg h1 h2 a ρ hA
    have a1 := (frame_mem_valuation_bounds p hE H hF h1).1 a ρ hA
    have a2 := (frame_mem_valuation_bounds p hE H hF h2).1 a ρ hA
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))).mp a2)
  have hY : s * z ^ mQ / (algebraMap (PadicAlgCl p) F (scalar4 / nuPrime) * z ^ hP5) =
      s * aeval z Q / aeval z P * (aeval z P / (algebraMap (PadicAlgCl p) F scalar4 * z ^ hP5)) *
        (algebraMap (PadicAlgCl p) F nuPrime * z ^ mQ / aeval z Q) := by
    have hMapFactorNeZero : algebraMap (PadicAlgCl p) F nuPrime ≠ 0 := (_root_.map_ne_zero _).mpr hNuLe5
    have hMapScalarNeZero : algebraMap (PadicAlgCl p) F scalar4 ≠ 0 := (_root_.map_ne_zero _).mpr hScalarNeZero3
    rw [map_div₀]
    field_simp
  have hYBound : ∀ a ρ, AdmissibleRadius c a ρ →
      H.v a ρ (s * z ^ mQ / (algebraMap (PadicAlgCl p) F (scalar4 / nuPrime) * z ^ hP5)) = 1 := by
    intro a ρ hA
    have hX1 : H.v a ρ (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = (s * aeval z Q / aeval z P - 1) + 1 := by ring
      rw [e, Valuation.map_add_eq_of_lt_right _ ?_, Valuation.map_one]
      rw [Valuation.map_one]
      exact hNz2 a ρ hA
    rw [hY, map_mul, map_mul, hX1,
      hv1 _ (div_ne_zero hEvalAux hNormAux) hP1 (by rw [inv_div]; exact hP2) a ρ hA,
      hv1 _ (div_ne_zero hNQ hZero2) hQBound (by rw [inv_div]; exact hQLower) a ρ hA, one_mul, one_mul]
  have hs' : s * z ^ mQ ∈ compare_of_coordinate_dependence z c η := mul_mem_frame p hs (z_pow_mem_frame z η c mQ)
  have hBounds2 := div_monomial_mem_of_frame_val_bound p hE H hF hs' hν hmP (fun a ρ hA => by
    rw [show s * z ^ mQ = s * z ^ mQ / (algebraMap (PadicAlgCl p) F (scalar4 / nuPrime) * z ^ hP5) *
        (algebraMap (PadicAlgCl p) F (scalar4 / nuPrime) * z ^ hP5) from (div_mul_cancel₀ _ hN).symm,
      map_mul, hYBound a ρ hA, one_mul])
  refine ⟨scalar4 / nuPrime, mQ, hP5, hν, hBounds2, ?_⟩
  have hinv := inv_mem_frame_of_val_eq_one p hE H hF hBounds2 hρ (hYBound 0 ρ hρ)
  rwa [inv_div] at hinv

theorem valuationOrder_mul2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero hγ⟩
  obtain ⟨y, rfl⟩ : ∃ y : Multiplicative (ℝ ×ₗ ℤ), (y : Γ) = δ := ⟨_, WithZero.coe_unzero hδ⟩
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem valuationOrder_div {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ / δ) = secondaryOrder γ - secondaryOrder δ := by
  have h := valuationOrder_mul2 (div_ne_zero hγ hδ) hδ
  rw [div_mul_cancel₀ γ hδ] at h
  omega

theorem compare_one_iff_order_of_dim_zero {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) :
    (γ ≤ 1 ↔ 0 ≤ secondaryOrder γ) ∧ (γ = 1 ↔ secondaryOrder γ = 0) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero h0⟩
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, WithZero.coe_inj, ← Multiplicative.toAdd_le,
    toAdd_one, ← toAdd_eq_zero]
  generalize Multiplicative.toAdd x = q at hl ⊢
  rw [Prod.Lex.le_iff]
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ w : ℝ × ℤ, toLex w = q := ⟨ofLex q, rfl⟩
  simp only [ofLex_toLex] at hl ⊢
  subst hl
  constructor
  · simp
  · constructor
    · intro h
      have h2 := congrArg (fun q => (ofLex q).2) h
      simp only [ofLex_toLex, ofLex_zero, Prod.snd_zero] at h2
      simp [h2]
    · intro h
      have : n = 0 := by omega
      subst this; rfl

theorem place_shift_eq_one_of_ne (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    {b t : PadicAlgCl p} (hb : InOpenDiscOrAnnulus c b) (ht : t ≠ b) :
    H.u b (z - algebraMap (PadicAlgCl p) F t) = 1 := by
  have hP := H.place b hb
  have h1 : H.u b (algebraMap (PadicAlgCl p) F (b - t)) = 1 := by
    have hNonzero : algebraMap (PadicAlgCl p) F (b - t) ≠ 0 := by
      simpa [sub_eq_zero] using ht.symm
    exact (compare_one_iff_order_of_dim_zero ((Valuation.ne_zero_iff _).mpr hNonzero) (hP.1.1 _)).2.mpr (hP.1.2 _)
  have h2 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have reduction_main2 := hP.2
    have hNonzero : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h; rw [h] at reduction_main2; simp [secondaryOrder] at reduction_main2
    have hl := compare_one_iff_order_of_dim_zero hNonzero (hP.1.1 _)
    refine lt_of_le_of_ne (hl.1.mpr (by omega)) ?_
    intro h; have := hl.2.mp h; omega
  have e : z - algebraMap (PadicAlgCl p) F t =
      (z - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F (b - t) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]

theorem polynomial_normalization_by_order_sum (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (n : ℕ) : ∀ (s : F) (T : Finset (PadicAlgCl p)), s ∈ compare_of_coordinate_dependence z c η → s ≠ 0 → (∀ b ∈ T, InOpenDiscOrAnnulus c b) →
      (∀ b, InOpenDiscOrAnnulus c b → secondaryOrder (H.u b s) ≠ 0 → b ∈ T) → ∑ b ∈ T, (secondaryOrder (H.u b s)).toNat = n →
      ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ compare_of_coordinate_dependence z c η ∧
        aeval z P / (s * z ^ k) ∈ compare_of_coordinate_dependence z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hZero : z ≠ 0 := by simpa using hz X X_ne_zero
  induction n with
  | zero =>
    intro s T hs h0 _ hT hn
    have hu : ∀ a, InOpenDiscOrAnnulus c a → H.u a s = 1 := by
      intro a ha
      have hl := compare_one_iff_order_of_dim_zero ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
      have hle := hl.1.mp ((frame_mem_valuation_bounds p hE H hF hs).2 a ha)
      refine hl.2.mpr ?_
      by_contra reduction_main2
      have := (Finset.sum_eq_zero_iff.mp hn) a (hT a ha reduction_main2)
      omega
    obtain ⟨ν, k, m, hν, h1, h2⟩ := monomial_normalization_of_unit_places p hE H hF hs h0 hu
    have e : aeval z (C ν * X ^ m) = algebraMap (PadicAlgCl p) F ν * z ^ m := by simp
    refine ⟨C ν * X ^ m, k, by simp [hν], ?_, ?_⟩
    · rw [e]; exact h1
    · rw [e]; exact h2
  | succ n ih =>
    intro s T hs h0 hTi hT hn
    obtain ⟨a, haSpec, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hn]; omega : ∑ b ∈ T, (secondaryOrder (H.u b s)).toNat ≠ 0)
    have ha := hTi a haSpec
    have hla := compare_one_iff_order_of_dim_zero ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
    have reduction_main2 : 0 < secondaryOrder (H.u a s) := by
      have := hla.1.mp ((frame_mem_valuation_bounds p hE H hF hs).2 a ha); omega
    have hlt : H.u a s < 1 := lt_of_le_of_ne ((frame_mem_valuation_bounds p hE H hF hs).2 a ha)
      (fun h => by have := hla.2.mp h; omega)
    have hza : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
      simpa using hz (X - C a) (X_sub_C_ne_zero a)
    set e : ℕ := if c = 0 then 0 else 1 with he
    have hwe : (if c = 0 then 1 else z) = z ^ e := by
      rw [he]; split_ifs <;> simp
    set s' := s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) with hs'
    have hSPrimeMem : s' ∈ compare_of_coordinate_dependence z c η := div_supported_factor_mem_frame p hE H hF hs ha hlt
    have hsNonzero : s' ≠ 0 := by
      rw [hs', hwe]; exact div_ne_zero (mul_ne_zero h0 (pow_ne_zero _ hZero)) hza
    have hw : ∀ b, InOpenDiscOrAnnulus c b → H.u b (if c = 0 then 1 else z) = 1 := by
      intro b hb
      split_ifs with hc
      · exact map_one _
      · have hNonneg6 : (0 : PadicAlgCl p) ≠ b := by
          rintro rfl; rcases hb.2 with h | h
          · exact hc h
          · rw [norm_zero] at h; linarith [norm_nonneg c]
        simpa using place_shift_eq_one_of_ne p H hb hNonneg6
    have hu' : ∀ b, InOpenDiscOrAnnulus c b → H.u b s' =
        H.u b s / H.u b (z - algebraMap (PadicAlgCl p) F a) := by
      intro b hb; rw [hs', map_div₀, map_mul, hw b hb, mul_one]
    have hOther : ∀ b, InOpenDiscOrAnnulus c b → b ≠ a → secondaryOrder (H.u b s') = secondaryOrder (H.u b s) := by
      intro b hb hba
      rw [hu' b hb, place_shift_eq_one_of_ne p H hb (Ne.symm hba), div_one]
    have hat : secondaryOrder (H.u a s') = secondaryOrder (H.u a s) - 1 := by
      rw [hu' a ha, valuationOrder_div ((Valuation.ne_zero_iff _).mpr h0)
        ((Valuation.ne_zero_iff _).mpr hza), (H.place a ha).2]
    obtain ⟨P', k', hP', h1, h2⟩ := ih s' T hSPrimeMem hsNonzero hTi (by
      intro b hb hNonneg6
      by_cases hba : b = a
      · rw [hba]; exact haSpec
      · exact hT b hb (by rwa [hOther b hb hba] at hNonneg6)) (by
      have hsum := Finset.add_sum_erase T (fun b => (secondaryOrder (H.u b s)).toNat) haSpec
      have hsum' := Finset.add_sum_erase T (fun b => (secondaryOrder (H.u b s')).toNat) haSpec
      have hcong : ∑ b ∈ T.erase a, (secondaryOrder (H.u b s')).toNat =
          ∑ b ∈ T.erase a, (secondaryOrder (H.u b s)).toNat := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hOther b (hTi b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)]
      rw [hat] at hsum'
      omega)
    have hPPrimeAux3 := hz P' hP'
    refine ⟨(X - C a) * P', k' + e, mul_ne_zero (X_sub_C_ne_zero a) hP', ?_, ?_⟩
    · convert h1 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring
    · convert h2 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring

theorem exists_polynomial_normalization (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : IsIntegralAnnulusPresentation z c η Φ) (H : Hypotheses2 D z c) (hF : H.IsAdapted3 η)
    (hs : s ∈ compare_of_coordinate_dependence z c η) (h0 : s ≠ 0) :
    ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ compare_of_coordinate_dependence z c η ∧
      aeval z P / (s * z ^ k) ∈ compare_of_coordinate_dependence z c η := by
  exact polynomial_normalization_by_order_sum p hE H hF _ s (finite_supported_nonzero_orders p hE H hF h0).toFinset hs h0
    (fun b hb => ((Set.Finite.mem_toFinset _).mp hb).1)
    (fun b hb reduction_main2 => (Set.Finite.mem_toFinset _).mpr ⟨hb, reduction_main2⟩) rfl

end FrameNormalization

theorem basic_bound_from_admissible_frame : BasicBoundFromAdmissibleFrame := by
  unfold BasicBoundFromAdmissibleFrame Over
  intro p _ F _ _ D z c η Φ hE H hF
  unfold HasCoprimeRationalUnitFactorization
  intro g hg
  obtain ⟨κ, s, t, hs, ht, hPos12, rfl⟩ := FrameNormalization.exists_scalar_mul_frame_quotient p hE g
  have hκ : κ ≠ 0 := by rintro rfl; simp at hg
  have hs0 : s ≠ 0 := by rintro rfl; simp at hg
  have hMapKappaNeZero : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  obtain ⟨Ps, hsCompat, hPs, h1, h2⟩ := FrameNormalization.exists_polynomial_normalization p hE H hF hs hs0
  obtain ⟨CoordinateFamily, kt, hPAux, h3, h4⟩ := FrameNormalization.exists_polynomial_normalization p hE H hF ht hPos12
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hZero : z ≠ 0 := by simpa using hz X X_ne_zero
  have hzs : aeval z Ps ≠ 0 := hz Ps hPs
  have hzt : aeval z CoordinateFamily ≠ 0 := hz CoordinateFamily hPAux
  set P0 : (PadicAlgCl p)[X] := C κ * Ps * X ^ kt with hP0
  set hQZero2 : (PadicAlgCl p)[X] := CoordinateFamily * X ^ hsCompat with hQNonneg
  have hPZeroNeZero2 : P0 ≠ 0 := by simp [hP0, hκ, hPs]
  have hPOneNeZero : hQZero2 ≠ 0 := by simp [hQNonneg, hPAux]
  have hdNonneg : GCDMonoid.gcd P0 hQZero2 ≠ 0 := gcd_ne_zero_of_right hPOneNeZero
  have hParam3 := EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_left P0 hQZero2)
  have ratIntegersEquivInt := EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_right P0 hQZero2)
  have hP : P0 / GCDMonoid.gcd P0 hQZero2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hParam3; exact hPZeroNeZero2 hParam3.symm
  have hQ : hQZero2 / GCDMonoid.gcd P0 hQZero2 ≠ 0 := by
    intro h; rw [h, mul_zero] at ratIntegersEquivInt; exact hPOneNeZero ratIntegersEquivInt.symm
  have ha := hz _ hdNonneg
  have e1 := congrArg (aeval z) hParam3
  have e2 := congrArg (aeval z) ratIntegersEquivInt
  simp only [map_mul, hP0, hQNonneg, aeval_C, map_pow, aeval_X] at e1 e2
  have f670928 : aeval z (P0 / GCDMonoid.gcd P0 hQZero2) = algebraMap (PadicAlgCl p) F κ * aeval z Ps * z ^ kt /
      aeval z (GCDMonoid.gcd P0 hQZero2) := by
    rw [eq_div_iff ha, mul_comm]; exact e1
  have eq : aeval z (hQZero2 / GCDMonoid.gcd P0 hQZero2) = aeval z CoordinateFamily * z ^ hsCompat / aeval z (GCDMonoid.gcd P0 hQZero2) := by
    rw [eq_div_iff ha, mul_comm]; exact e2
  refine ⟨P0 / GCDMonoid.gcd P0 hQZero2, hQZero2 / GCDMonoid.gcd P0 hQZero2, isCoprime_div_gcd_div_gcd hPOneNeZero, hP, hQ,
    ?_, ?_⟩
  · convert FrameNormalization.mul_mem_frame p h1 h4 using 1
    rw [f670928, eq]
    field_simp
  · convert FrameNormalization.mul_mem_frame p h2 h3 using 1
    rw [f670928, eq]
    field_simp

end ArithmeticCore.PadicCubicGrowth
