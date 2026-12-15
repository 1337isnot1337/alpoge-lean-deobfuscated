/- Reading edition
Develops valuation formulas for Gaussian rays and their germs, using dominant polynomial
coefficients to bound logarithmic derivatives and establish restriction and finiteness
properties for atlases.
-/

import P.Arithmetic.A.AtlasAndRadiusGraphReductions

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

theorem exists_nonzero_norm_between_and_one (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, htNe24, htLtOne4⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htNe24 hM'
  have hnPos19 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hnPos19
  have hNormYPow : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (hNormYPow ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem exists_two_norms_between_and_one (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, hxLt, hx1⟩ := exists_nonzero_norm_between_and_one p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := exists_nonzero_norm_between_and_one p ‖x‖ hx1
  exact ⟨x, y, hx, hy, hxLt, hxy, hy1⟩

theorem admissible_zero_of_norm_between {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : AdmissibleRadius c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem admissible_div_of_norm_between {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : AdmissibleRadius c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem eq_lex_dim_neg_order (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem le_iff_dim_or_order (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ size2 γ < size2 δ ∨ (size2 γ = size2 δ ∧ secondaryOrder δ ≤ secondaryOrder γ) := by
  rw [eq_lex_dim_neg_order γ hγ, eq_lex_dim_neg_order δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← eq_lex_dim_neg_order γ hγ, ← eq_lex_dim_neg_order δ hδ]

theorem ray_value_z_eq_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (ρ : PadicAlgCl p) (h : AdmissibleRadius c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.ultrametric2 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have hNonzero : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq hNonzero).mp h1

theorem exists_deriv_ray_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (hs : H.normalizedField) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, AdmissibleRadius c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have hValEq : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, ray_value_z_eq_radius H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have hNonzero74 : H.v 0 ρ q ≠ 0 := by
    rw [hValEq, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq hNonzero74] at h2
  rw [h2, hValEq]

theorem germ_order_of_ray_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    secondaryOrder (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, hBound154⟩ := hw
  have hlg : ∀ ρ, AdmissibleRadius c 0 ρ → size2 (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, hxNorm2, hProdAux5⟩ := exists_nonzero_norm_between_and_one p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (admissible_zero_of_norm_between hx0 hxNorm2 hProdAux5)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := hBound154 g hg0
  obtain ⟨x, y, hx, hy, hxLt, hxy, hy1⟩ := exists_two_norms_between_and_one p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      size2 (w g) + (secondaryOrder (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := admissible_div_of_norm_between hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := admissible_zero_of_norm_between hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx hxLt (hxy.trans hy1)
  have e2 := key y hy (hxLt.trans hxy) hy1
  have hLogLt7 : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((secondaryOrder (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) hLogLt7.ne

theorem germ_le_of_ray_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, hBound154⟩ := hw
  obtain ⟨x0, hx0, hxNorm2, hProdAux5⟩ := exists_nonzero_norm_between_and_one p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (admissible_zero_of_norm_between hx0 hxNorm2 hProdAux5)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨radiusG, hRadiusGLt, hValEq72⟩ := hBound154 g hg
  obtain ⟨radiusH, hRadiusHLt, hSpecH⟩ := hBound154 h hh
  have hM1 : max (max radiusG radiusH) ‖c‖ < 1 := max_lt (max_lt hRadiusGLt hRadiusHLt) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max radiusG radiusH) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      size2 (w g) + (secondaryOrder (w g) : ℝ) * Real.log ‖x‖ ≤ size2 (w h) + (secondaryOrder (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : radiusG < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : radiusH < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, hSelectEq⟩ : ∃ ρ, AdmissibleRadius c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, admissible_div_of_norm_between (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, admissible_zero_of_norm_between hx hcx h2, by simp⟩
    have eg := hValEq72 ρ hρ (by rw [hSelectEq]; exact hgx)
    have hSpecRho := hSpecH ρ hρ (by rw [hSelectEq]; exact hhx)
    rw [hSelectEq] at eg hSpecRho
    rw [← eg, ← hSpecRho]
    have hgValNeZero : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have hValHNeZero : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (le_iff_dim_or_order _ _ hgValNeZero hValHNeZero).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have hWgNeZero : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hWhNeZero : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [le_iff_dim_or_order _ _ hWgNeZero hWhNeZero]
  rcases lt_trichotomy (size2 (w g)) (size2 (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, hxLt, hx1⟩ := exists_nonzero_norm_between_and_one p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx hxLt hx1
    have hPowBound44 : (0 : ℝ) < (secondaryOrder (w h) : ℝ) - secondaryOrder (w g) := by
      have : secondaryOrder (w g) < secondaryOrder (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg hPowBound44 hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := size2 (w g) - size2 (w h) with hd
    set e := |(secondaryOrder (w h) : ℝ) - secondaryOrder (w g)| with he
    have hDPos : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have hNonzero74 : 0 < d / (e + 1) := div_pos hDPos (by linarith)
    have hExpLt5 : Real.exp (-(d / (e + 1))) < 1 :=
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, hxLt, hx1⟩ := exists_nonzero_norm_between_and_one p _ (max_lt hM1 hExpLt5)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) hxLt)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) hxLt) hx1
    have hPowBound44 : d ≤ ((secondaryOrder (w h) : ℝ) - secondaryOrder (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((secondaryOrder (w h) : ℝ) - secondaryOrder (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have hMulLe : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have hMulLt : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem germ_pairing_and_drop_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.IsOddRayValuation (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := germ_order_of_ray_monomial (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [ray_value_z_eq_radius _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, hKappaSpec⟩ := exists_deriv_ray_monomial (A.H i) (A.one4 i)
  have hDz := germ_order_of_ray_monomial (A.H i) b w hw (D (A.z i)) κ hκ _ hKappaSpec
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => germ_le_of_ray_le (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold SquareStepRayCover.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem eq_of_dim_and_order (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (size2 x, -secondaryOrder x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold size2 secondaryOrder
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem dim_of_lex2 (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem valuation_order_of_lex2 (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem dim_and_order_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [eq_of_dim_and_order x hx, eq_of_dim_and_order y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, dim_of_lex2, valuation_order_of_lex2]
  exact ⟨trivial, by ring⟩

theorem le_iff_dim_lt_or_order_ge {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  rw [eq_of_dim_and_order x hx, eq_of_dim_and_order y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [dim_of_lex2, valuation_order_of_lex2, neg_le_neg_iff]

theorem dim_and_order_one2 : size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, dim_of_lex2, valuation_order_of_lex2]
  simp

theorem dim_and_order_zero : size2 0 = 0 ∧ secondaryOrder 0 = 0 := by
  unfold size2 secondaryOrder
  simp

theorem le_one_iff_order_nonneg4 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) : x ≤ 1 ↔ 0 ≤ secondaryOrder x := by
  rw [le_iff_dim_lt_or_order_ge hx one_ne_zero, dim_and_order_one2.1, dim_and_order_one2.2, h0]
  simp

theorem eq_one_of_dim_order_zero4 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) (h1 : secondaryOrder x = 0) : x = 1 := by
  rw [eq_of_dim_and_order x hx, h0, h1, neg_zero]
  rfl

theorem place_value_const_eq_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_of_dim_order_zero4 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem value_eq_one_of_sub_one_lt_one {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem value_multiset_prod_dim_order {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ size2 (v s.prod) = (s.map fun x => size2 (v x)).sum ∧
      secondaryOrder (v s.prod) = (s.map fun x => secondaryOrder (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [dim_and_order_one2]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (dim_and_order_mul ha h0).1, (dim_and_order_mul ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem aeval_eq_leading_coeff_mul_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem sum_eq_indicator_eq_count {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem order_z_sub_const {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      secondaryOrder (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hPlace14, h1⟩ := H.place a ha
  have hNonzero : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, dim_and_order_zero.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNonzero, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((le_one_iff_order_nonneg4 hNonzero (hPlace14.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, dim_and_order_one2.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      place_value_const_eq_one hPlace14 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, dim_and_order_one2.2⟩

theorem order_aeval_eq_root_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ secondaryOrder (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have hPlace14 := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    place_value_const_eq_one hPlace14 (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := value_multiset_prod_dim_order (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (order_z_sub_const H ha α).1)
  rw [aeval_eq_leading_coeff_mul_roots, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← sum_eq_indicator_eq_count]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (order_z_sub_const H ha α).2

theorem ray_dim_const_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      size2 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem ray_const_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (ray_dim_const_eq_log_norm H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [le_iff_dim_lt_or_order_ge (ray_dim_const_eq_log_norm H a ρ ht).1 (ray_dim_const_eq_log_norm H a ρ hs).1,
    (ray_dim_const_eq_log_norm H a ρ ht).2, (ray_dim_const_eq_log_norm H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem disc_value_z_eq_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.ultrametric2 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have hNonzero := (ray_dim_const_eq_log_norm H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq hNonzero).1 h

theorem disc_value_z_sub_const {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := disc_value_z_eq_radius H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact ray_const_lt_of_norm_lt H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact ray_const_lt_of_norm_lt H 0 ρ h)]

theorem eventual_dim_prod_linear_factors {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, AdmissibleRadius 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      size2 (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [dim_and_order_one2]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (disc_value_z_sub_const H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := ray_dim_const_eq_log_norm H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (dim_and_order_mul hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (disc_value_z_sub_const H hρ α).2 hlt
      have hc := ray_dim_const_eq_log_norm H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (dim_and_order_mul hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem eventual_dim_aeval_of_root_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, AdmissibleRadius 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      size2 (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := eventual_dim_prod_linear_factors H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := ray_dim_const_eq_log_norm H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [aeval_eq_leading_coeff_mul_roots, map_mul, (dim_and_order_mul hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem exists_two_radii_below_one (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hNormRhoPow : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have hRhoNeZero9 : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at hNormRhoPow; linarith
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.2 hRhoNeZero9
  have hNormRhoLt : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have hMaxLtNorm : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have hNormSigmaSq : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have hSigmaPos3 : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at hNormSigmaSq; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) hMaxLtNorm, ?_, hσ1, hRhoNeZero9⟩
  nlinarith

theorem disc_germ_order_nonneg {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, InOpenDiscOrAnnulus c a → H.u a g ≤ 1) : 0 ≤ secondaryOrder (w g) := by
  subst hc
  by_cases hgZero6 : g = 0
  · rw [hgZero6, map_zero, dim_and_order_zero.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g hgZero6
  obtain ⟨r, hr1, hr⟩ := hw.2 g hgZero6
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → AdmissibleRadius 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have hWitness : ∀ ρ, AdmissibleRadius 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := value_eq_one_of_sub_one_lt_one _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have hQNeZero23 : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, hQNeZero23, e1⟩
  obtain ⟨radius26, sigma, -, hP0Spec, hSigmaLtOne, hRhoNormPos⟩ := exists_two_radii_below_one p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := hWitness radius26 (hadm radius26 hRhoNormPos (hP0Spec.trans hSigmaLtOne))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, InOpenDiscOrAnnulus 0 a →
      secondaryOrder (H.u a (Polynomial.aeval z Q)) ≤ secondaryOrder (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have hPlace14 := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := place_value_const_eq_one hPlace14 h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 hgZero6
    have hQNeZero23 := (order_aeval_eq_root_count H.toHypotheses2 ha Q hQ).1
    have hs := (dim_and_order_mul hg0 hQNeZero23).2
    rw [e1] at hs
    have hgaBound := (le_one_iff_order_nonneg4 hg0 (hPlace14.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : InOpenDiscOrAnnulus 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(order_aeval_eq_root_count H.toHypotheses2 ha' Q hQ).2, (order_aeval_eq_root_count H.toHypotheses2 ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨radiusP, hRadiusPLt, AP, hP'⟩ := eventual_dim_aeval_of_root_count H.toHypotheses2 P hP
  obtain ⟨radiusQ, hRadiusQLt, hEventQ, hQ'⟩ := eventual_dim_aeval_of_root_count H.toHypotheses2 Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max radiusP radiusQ) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → size2 (w g) + secondaryOrder (w g) * Real.log ‖t‖ = AP - hEventQ +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht htLtOne4 t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have hRadiusPLtNorm : radiusP < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hNormGtSections : radiusQ < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have hAdmT := hadm t t0 htLtOne4
    obtain ⟨-, -, e⟩ := hWitness t hAdmT
    obtain ⟨hp0, hp1⟩ := hP' t hAdmT hRadiusPLtNorm
    obtain ⟨hNonzero74, hRatioLt4⟩ := hQ' t hAdmT hNormGtSections
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (dim_and_order_mul hg0 hNonzero74).1
    rw [e, hp1, hRatioLt4] at hm
    have hBound154 := hr t hAdmT (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at hBound154
    linarith
  obtain ⟨ρ, σ, hR, hRhoLtSigma, hσ1, hRhoNeZero9⟩ :=
    exists_two_radii_below_one p (max r (max radiusP radiusQ)) (max_lt hr1 (max_lt hRadiusPLt hRadiusQLt))
  have hSigmaNeZero5 : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt hRhoLtSigma)
  have hKeyRho := key ρ hR (hRhoLtSigma.trans hσ1) hRhoNeZero9
  have hKeySigma := key σ (hR.trans hRhoLtSigma) hσ1 hSigmaNeZero5
  have hLogLt7 : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 hRhoNeZero9) hRhoLtSigma
  have hOrderBound : ((secondaryOrder (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination hKeySigma - hKeyRho
  rcases mul_eq_zero.1 hOrderBound with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (secondaryOrder (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem disc_germ_bound_of_base_order_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, InOpenDiscOrAnnulus (A.c i) a → ∀ g ∈ base, secondaryOrder ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.HasOrderControlAwayFromBase base (i, 0) w :=
  ⟨{a | InOpenDiscOrAnnulus (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => disc_germ_order_nonneg (A.H i) hc w hw g hg⟩

namespace rat_restricts_of_param_ne_zero

open Polynomial

def IsStrictlyDominant {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def IsFirstMaxIndex {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem eq_lex_dim_zero_of_order_zero {γ : Γ} (h : γ ≠ 0) (ho : secondaryOrder γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [secondaryOrder, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [size2, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem le_iff_dim_le_of_order_zero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : secondaryOrder γ = 0) (h2 : secondaryOrder δ = 0) :
    γ ≤ δ ↔ size2 γ ≤ size2 δ := by
  have e1 := eq_lex_dim_zero_of_order_zero hγ h1
  have e2 := eq_lex_dim_zero_of_order_zero hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem base_indicator_le_iff_dim_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationSystem p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.projectedUnitValuation x ≤ S.projectedUnitValuation y ↔ size2 (S.w d x) ≤ size2 (S.w d y) := by
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.real2 x) (S.real2 y), ← S.size d x, ← S.size d y]

theorem coeff_shifted_euler_derivative {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem shifted_euler_derivative_mul {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem shifted_euler_derivative_pow_succ {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem shifted_euler_monomial_pow_eq_zero {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [coeff_shifted_euler_derivative, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem const_mul_X_pow_pow {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_mul_monomial_add {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem coeff_euler_geometric_term_eq_zero {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := shifted_euler_derivative_mul (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [shifted_euler_derivative_pow_succ, shifted_euler_monomial_pow_eq_zero, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [coeff_shifted_euler_derivative, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have hNonzero : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left hNonzero

theorem coeff_neg_euler_geometric_sum_zero {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := coeff_euler_geometric_term_eq_zero B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem shifted_euler_geometric_identity {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have hTEq : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [hTEq]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem norm_sum_le_of_forall_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_forall_lt2 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem weighted_coeff_mul_le {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine norm_sum_le_of_forall_le _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem weighted_coeff_pow_le {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact weighted_coeff_mul_le _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem weighted_coeff_monomial_le {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem exists_max_weighted_coeff {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem dominant_weight_pos_and_max {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsStrictlyDominant P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem mul_max_of_strictly_dominant {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : IsStrictlyDominant P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := dominant_weight_pos_and_max P r hr k hP
  have hBound := weighted_coeff_mul_le P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using hBound (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hNormMul2 : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have hRestNorm : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, hNormMul2]
        positivity
      refine norm_sum_lt_of_forall_lt2 _ _ _ hpos fun x hx => ?_
      obtain ⟨hNe, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply hNe
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, hNormMul2, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hRestNorm.ne', max_eq_left hRestNorm.le, hNormMul2]
  exact ⟨fun n => heq ▸ hBound n, heq⟩

theorem exists_uniform_dominance_ratio {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsStrictlyDominant P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (dominant_weight_pos_and_max P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, hnPos19, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have hNeK : n0 ≠ k := Finset.ne_of_mem_erase hnPos19
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 hNeK), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem remainder_and_euler_coeff_le {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [coeff_shifted_euler_derivative, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem wronskian_bound_of_strict_dominance {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsStrictlyDominant P r k) (hQ : IsStrictlyDominant Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with hSigmaNeZero5 | hSigmaNeZero5
  · refine ⟨0, ?_⟩
    rw [hSigmaNeZero5, norm_zero, zero_mul, zero_mul]
    positivity
  have hSigmaPos3 : 0 < ‖σ‖ := norm_pos_iff.2 hSigmaNeZero5
  obtain ⟨hDomPosP, hDomMaxP⟩ := dominant_weight_pos_and_max P r hr k hP
  obtain ⟨hDomPosQ, hDomMaxQ⟩ := dominant_weight_pos_and_max Q r hr k' hQ
  obtain ⟨ratioP, hδ1, hRatioPLeOne, hdP⟩ := exists_uniform_dominance_ratio P r hr k hP
  obtain ⟨ratioQ, hδ2, hDeltaLt, hDomQ⟩ := exists_uniform_dominance_ratio Q r hr k' hQ
  have hMaxLt2 : max ratioP ratioQ < 1 := max_lt hRatioPLeOne hDeltaLt
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hSigmaPos3 hMaxLt2
  have hNonneg77 : 0 ≤ max ratioP ratioQ := le_max_of_le_left hδ1
  obtain ⟨hRemP, htP⟩ := remainder_and_euler_coeff_le P r hr k _ hNonneg77 fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDomPosP.le)
  obtain ⟨hRemQ, hEulerQ⟩ := remainder_and_euler_coeff_le Q r hr k' _ hNonneg77 fun n hn =>
    (hDomQ n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hDomPosQ.le)
  obtain ⟨δ, hDeltaEq⟩ : ∃ x : ℝ, x = max ratioP ratioQ := ⟨_, rfl⟩
  rw [← hDeltaEq] at hM hNonneg77 hMaxLt2 hRemP htP hRemQ hEulerQ
  obtain ⟨domTermP, hPDef5⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← hPDef5] at hDomPosP hDomMaxP hRemP htP ⊢
  obtain ⟨πQ, hQDef2⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← hQDef2] at hDomPosQ hDomMaxQ hRemQ hEulerQ ⊢
  obtain ⟨leadMonoP, hLeadMonoP⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨leadMonoQ, hLeadMonoQ⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← hLeadMonoP] at hRemP htP
  rw [← hLeadMonoQ] at hRemQ hEulerQ
  obtain ⟨tailP, hTailP⟩ : ∃ B, B = leadMonoP - P := ⟨_, rfl⟩
  obtain ⟨tailQ, hTailQ⟩ : ∃ B, B = leadMonoQ - Q := ⟨_, rfl⟩
  rw [← hTailP] at hRemP htP
  rw [← hTailQ] at hRemQ hEulerQ
  obtain ⟨eulerTailP, hTPDef⟩ : ∃ t, t = X * derivative tailP - C (k : PadicAlgCl p) * tailP := ⟨_, rfl⟩
  obtain ⟨eulerTailQ, hTQDef⟩ : ∃ t, t = X * derivative tailQ - C (k' : PadicAlgCl p) * tailQ := ⟨_, rfl⟩
  rw [← hTPDef] at htP
  rw [← hTQDef] at hEulerQ
  obtain ⟨GP, hGeomP⟩ : ∃ G, G = ∑ i ∈ Finset.range M, tailP ^ i * leadMonoP ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨geomQ, hGeomQ⟩ : ∃ G, G = ∑ i ∈ Finset.range M, tailQ ^ i * leadMonoQ ^ (M - 1 - i) := ⟨_, rfl⟩
  have hCoeffPos4 : X * derivative leadMonoP - C (k : PadicAlgCl p) * leadMonoP = 0 := by
    have h := shifted_euler_monomial_pow_eq_zero (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [hLeadMonoP]
    exact h
  have hDiffEq14 : X * derivative leadMonoQ - C (k' : PadicAlgCl p) * leadMonoQ = 0 := by
    have h := shifted_euler_monomial_pow_eq_zero (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [hLeadMonoQ]
    exact h
  have hPApprox3 := shifted_euler_geometric_identity P leadMonoP tailP eulerTailP GP (k : PadicAlgCl p) M hCoeffPos4 hTailP hTPDef hGeomP
  have hQApprox3 := shifted_euler_geometric_identity Q leadMonoQ tailQ eulerTailQ geomQ (k' : PadicAlgCl p) M hDiffEq14 hTailQ hTQDef hGeomQ
  have hCoeffPZero : (-eulerTailP * GP).coeff (k * M) = 0 :=
    coeff_neg_euler_geometric_sum_zero tailP eulerTailP GP (P.coeff k) k M hTPDef (by rw [hGeomP, hLeadMonoP])
  have hCoeffQZero : (-eulerTailQ * geomQ).coeff (k' * M) = 0 :=
    coeff_neg_euler_geometric_sum_zero tailQ eulerTailQ geomQ (Q.coeff k') k' M hTQDef (by rw [hGeomQ, hLeadMonoQ])
  obtain ⟨Z, hZEq⟩ : ∃ Z, Z = (-eulerTailP * GP) * leadMonoQ ^ M - (-eulerTailQ * geomQ) * leadMonoP ^ M +
      C σ * (leadMonoP ^ M * leadMonoQ ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * leadMonoQ ^ M * (eulerTailP * tailP ^ M)) + P * leadMonoP ^ M * (eulerTailQ * tailQ ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (leadMonoP ^ M * leadMonoQ ^ M) =
      P * (Q * Z) + E := by
    have hCTau : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [hZEq, hE, hCTau]
    linear_combination (Q * leadMonoQ ^ M) * hPApprox3 - (P * leadMonoP ^ M) * hQApprox3
  have hLeadPowP : leadMonoP ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [hLeadMonoP, const_mul_X_pow_pow]
  have hLeadPowQ : leadMonoQ ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [hLeadMonoQ, const_mul_X_pow_pow]
  have hZCoeff : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have hLeadProd : C σ * (leadMonoP ^ M * leadMonoQ ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [hLeadPowP, hLeadPowQ, pow_add, C_mul, C_mul]
      ring
    rw [hZEq, coeff_add, coeff_sub, hLeadProd, coeff_C_mul_X_pow, if_pos rfl, hLeadPowQ,
      coeff_mul_monomial_add, hCoeffPZero, zero_mul, hLeadPowP, add_comm (k * M) (k' * M),
      coeff_mul_monomial_add, hCoeffQZero, zero_mul, sub_zero, zero_add]
  obtain ⟨topIndex, hj0⟩ := exists_max_weighted_coeff Z r hr
  have hμ : ‖σ‖ * (domTermP ^ M * πQ ^ M) ≤ ‖Z.coeff topIndex‖ * r ^ topIndex := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [hZCoeff, hPDef5, hQDef2, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have hPos72 : 0 < domTermP ^ M * πQ ^ M := mul_pos (pow_pos hDomPosP M) (pow_pos hDomPosQ M)
  have hTopPos : 0 < ‖Z.coeff topIndex‖ * r ^ topIndex := lt_of_lt_of_le (mul_pos hSigmaPos3 hPos72) hμ
  have hDomQZ := mul_max_of_strictly_dominant Q Z r hr k' topIndex hQ hj0
  have hProdBound11 := mul_max_of_strictly_dominant P (Q * Z) r hr k (k' + topIndex) hP hDomQZ.1
  have hProdCoeffEq : ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex)) =
      domTermP * (πQ * (‖Z.coeff topIndex‖ * r ^ topIndex)) := by
    rw [hProdBound11.2, hDomQZ.2, hPDef5, hQDef2]
  have hCoeffBoundP : ∀ n, ‖(leadMonoP ^ M).coeff n‖ * r ^ n ≤ domTermP ^ M :=
    weighted_coeff_pow_le leadMonoP r hr _ hDomPosP.le (by rw [hLeadMonoP, hPDef5]; exact weighted_coeff_monomial_le _ _ r hr) M
  have hCoeffBoundQ : ∀ n, ‖(leadMonoQ ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    weighted_coeff_pow_le leadMonoQ r hr _ hDomPosQ.le (by rw [hLeadMonoQ, hQDef2]; exact weighted_coeff_monomial_le _ _ r hr) M
  have hsP : 0 ≤ δ * domTermP := mul_nonneg hNonneg77 hDomPosP.le
  have hDeltaPiNonneg : 0 ≤ δ * πQ := mul_nonneg hNonneg77 hDomPosQ.le
  have hPowBoundP := weighted_coeff_pow_le tailP r hr _ hsP hRemP M
  have hPowBoundQ := weighted_coeff_pow_le tailQ r hr _ hDeltaPiNonneg hRemQ M
  have h1 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg hDomPosQ.le (pow_nonneg hDomPosQ.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (weighted_coeff_mul_le Q (leadMonoQ ^ M) r hr _ _ hDomPosQ.le (pow_nonneg hDomPosQ.le M) hDomMaxQ hCoeffBoundQ)
    (weighted_coeff_mul_le eulerTailP (tailP ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP hPowBoundP)
  have h2 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg hDomPosP.le (pow_nonneg hDomPosP.le M))
    (mul_nonneg hDeltaPiNonneg (pow_nonneg hDeltaPiNonneg M))
    (weighted_coeff_mul_le P (leadMonoP ^ M) r hr _ _ hDomPosP.le (pow_nonneg hDomPosP.le M) hDomMaxP hCoeffBoundP)
    (weighted_coeff_mul_le eulerTailQ (tailQ ^ M) r hr _ _ hDeltaPiNonneg (pow_nonneg hDeltaPiNonneg M) hEulerQ hPowBoundQ)
  have hErrBound : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (domTermP * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * domTermP * (δ * domTermP) ^ M) = δ ^ (M + 1) * (domTermP * πQ) ^ (M + 1) := by
      ring
    have e2 : domTermP * domTermP ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (domTermP * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < domTermP * πQ := mul_pos hDomPosP hDomPosQ
  have hgt : ‖E.coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex)) <
      ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex)) := by
    rw [hProdCoeffEq]
    calc ‖E.coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex))
        ≤ δ ^ (M + 1) * (domTermP * πQ) ^ (M + 1) := hErrBound _
      _ ≤ δ ^ M * (domTermP * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hNonneg77 hMaxLt2.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (domTermP * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = domTermP * (πQ * (‖σ‖ * (domTermP ^ M * πQ ^ M))) := by ring
      _ ≤ domTermP * (πQ * (‖Z.coeff topIndex‖ * r ^ topIndex)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hDomPosQ.le) hDomPosP.le
  have hlt : ‖E.coeff (k + (k' + topIndex))‖ < ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have hWronskBound : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (leadMonoP ^ M * leadMonoQ ^ M)).coeff (k + (k' + topIndex))‖ = ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have hMonoPowProd : leadMonoP ^ M * leadMonoQ ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [hLeadPowP, hLeadPowQ, pow_add, C_mul]
    ring
  rw [hMonoPowProd, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at hWronskBound
  split_ifs at hWronskBound with hle
  · refine ⟨k + (k' + topIndex) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = domTermP ^ M * πQ ^ M := by
      rw [hPDef5, hQDef2, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + topIndex)) =
        r ^ (k + (k' + topIndex) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ hPos72
    calc ‖σ‖ * domTermP * πQ * (domTermP ^ M * πQ ^ M) = domTermP * (πQ * (‖σ‖ * (domTermP ^ M * πQ ^ M))) := by ring
      _ ≤ domTermP * (πQ * (‖Z.coeff topIndex‖ * r ^ topIndex)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hDomPosQ.le) hDomPosP.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex)) := hProdCoeffEq.symm
      _ = _ := by
          rw [← hWronskBound, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at hWronskBound
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + topIndex))‖ * r ^ (k + (k' + topIndex)) := by
      rw [hProdCoeffEq]
      exact mul_pos hDomPosP (mul_pos hDomPosQ hTopPos)
    rw [← hWronskBound, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem eventually_dominant_left_of_first_max {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsFirstMaxIndex P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      IsStrictlyDominant P r' k := by
  obtain ⟨hk, hmax, hPStrict⟩ := hP
  have hCoeffPos : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have hEvPos : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    hEvPos.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (hPStrict n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have hNonzero74 : 0 < r' / r := div_pos h0 hr
    have hRatioLt4 : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hRatioPowLt : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ hNonzero74 hRatioLt4 h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left hRatioPowLt (by positivity)

theorem wronskian_bound_of_first_max {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsFirstMaxIndex P r k) (hQ : IsFirstMaxIndex Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have hCoeffPos4 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have hDiffEq14 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, hEvLeft, hEvRight⟩ :=
    (h1.and (h2.and ((eventually_dominant_left_of_first_max P r hr k hP).and
      (eventually_dominant_left_of_first_max Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := wronskian_bound_of_strict_dominance P Q r' h0 k k' hEvLeft hEvRight τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem exists_first_max_index {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, IsFirstMaxIndex P r k := by
  obtain ⟨n0, hnPos19, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 hnPos19)) (pow_pos hr _)
  have hMaxCoeff : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, hMaxCoeff⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem first_max_index_unique {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : IsFirstMaxIndex P r a) (hb : IsFirstMaxIndex P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem first_max_of_strictly_dominant {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : IsStrictlyDominant P r k) : IsFirstMaxIndex P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem norm_sum_mul_lt_of_forall_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem norm_sum_mul_le_of_forall_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem weighted_antidiagonal_term_eq_mul {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem first_max_mul_and_weight {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : IsFirstMaxIndex A r a) (hB : IsFirstMaxIndex B r b) :
    IsFirstMaxIndex (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have hADomPos : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hBDomPos : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) hBDomPos
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) hADomPos
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hRestNorm : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg hr.le _) (mul_pos hADomPos hBDomPos) fun x hx => ?_
      obtain ⟨hNonzero, hx⟩ := Finset.mem_erase.1 hx
      rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact hNonzero (Prod.ext (by omega) (by omega))
    have hNormMul2 : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := weighted_antidiagonal_term_eq_mul A B r _ (a, b) hmem
    have hPowPos22 : 0 < r ^ (a + b) := pow_pos hr _
    have hNonzero : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at hNormMul2
      rw [hNormMul2] at hRestNorm
      exact lt_irrefl _ hRestNorm
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hNonzero, max_eq_left]
    · exact hNormMul2
    · rw [← hNormMul2] at hRestNorm
      exact (lt_of_mul_lt_mul_right hRestNorm hPowPos22.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos hADomPos hBDomPos))
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_le_of_forall_le _ _ (pow_nonneg hr.le _) (mul_pos hADomPos hBDomPos).le fun x hx => ?_
    rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) hADomPos.le
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg hr.le _) (mul_pos hADomPos hBDomPos) fun x hx => ?_
    rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem first_max_add_small {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : IsFirstMaxIndex A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    IsFirstMaxIndex (A + E) r m := by
  have hPowPos22 : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (hPowPos22 n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (hPowPos22 n)
  have hCoeffLt : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (hPowPos22 m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hCoeffLt),
      max_eq_left hCoeffLt.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem first_max_diff_of_ratio_approx {p : ℕ} [Fact p.Prime] (P0 polyQ2 P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (indexP dominantIndexQ : ℕ) (hP0 : IsStrictlyDominant P0 r indexP) (hQNeZero23 : IsStrictlyDominant polyQ2 r dominantIndexQ)
    (hRatioNear : ∃ j, ∀ n, ‖(P * polyQ2 - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', IsFirstMaxIndex P r k ∧ IsFirstMaxIndex Q r k' ∧ (k : ℤ) - k' = (indexP : ℤ) - dominantIndexQ := by
  obtain ⟨j, hj⟩ := hRatioNear
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have hPNeZero : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := exists_first_max_index Q hQ hr
  obtain ⟨k, hk⟩ := exists_first_max_index P hPNeZero hr
  have h1 := (first_max_mul_and_weight hr (first_max_of_strictly_dominant hr hP0) hk').1
  have h2 := first_max_add_small hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * polyQ2 - P0 * Q) = P * polyQ2 by ring] at h2
  have h3 := (first_max_mul_and_weight hr hk (first_max_of_strictly_dominant hr hQNeZero23)).1
  have he := first_max_index_unique h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem ray_aeval_eq_max_term {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hRhoNeZero9 : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact hRhoNeZero9
  have hCompCoeff : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.ultrametric2 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← hCompCoeff n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | hNonzero
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← hCompCoeff 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ hNonzero (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, hCompCoeff]⟩

theorem ray_const_le_iff_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem euler_ratio_dim_lower_of_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P0 polyQ2 P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : IsStrictlyDominant P0 ‖ρ‖ k) (hQNeZero23 : IsStrictlyDominant polyQ2 ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (hRatioNear : H.v 0 ρ (aeval z P * aeval z polyQ2 / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        size2 (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have hEvalNe20 : aeval z polyQ2 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hRatioNear
    exact lt_irrefl _ hRatioNear
  have hP0EvalNe : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hRatioNear
    exact lt_irrefl _ hRatioNear
  have hlt : H.v 0 ρ (aeval z (P * polyQ2 - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z polyQ2 / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * polyQ2 - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at hRatioNear
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero hP0EvalNe hQ
    exact (div_lt_one₀ hpos).1 hRatioNear
  have hExistsBound : ∃ j, ∀ n, ‖(P * polyQ2 - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (ray_aeval_eq_max_term H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((ray_aeval_eq_max_term H ρ hρ (P * polyQ2 - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [ray_const_le_iff_norm_le] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, indexQ, hLP, hMaxQ, hIdxLe⟩ := first_max_diff_of_ratio_approx P0 polyQ2 P Q ‖ρ‖ hr k k' hP0 hQNeZero23 hExistsBound
  obtain ⟨n, hn⟩ := wronskian_bound_of_first_max P Q ‖ρ‖ hr kl indexQ hLP hMaxQ τ
  have hIdxDiff : (kl : PadicAlgCl p) - (indexQ : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← hIdxLe]
    push_cast
    ring
  rw [hIdxDiff] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have htNe24 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have hValP3 : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (ray_aeval_eq_max_term H ρ hρ P).2
    rw [hm, ray_const_le_iff_norm_le, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have hQValNe : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff indexQ * ρ ^ indexQ)) := by
    obtain ⟨m, hm⟩ := (ray_aeval_eq_max_term H ρ hρ Q).2
    rw [hm, ray_const_le_iff_norm_le, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hMaxQ.2.1 m
  have hValLeN : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff indexQ * ρ ^ indexQ))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((ray_aeval_eq_max_term H ρ hρ N).1 n)
    rw [ray_const_le_iff_norm_le]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff indexQ * ρ ^ indexQ))) :=
        mul_le_mul' le_rfl (mul_le_mul' hValP3 hQValNe)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff indexQ * ρ ^ indexQ))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := hValLeN
  have hNonzero : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using htNe24)
  have hRatioNeZero : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact hNonzero (le_antisymm hle zero_le)
  refine ⟨hRatioNeZero, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (le_iff_dim_le_of_order_zero hNonzero ((Valuation.ne_zero_iff _).2 hRatioNeZero) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem ray_const_le_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem ray_const_strict_mono {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [le_iff_dim_le_of_order_zero hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem log_deriv_dim_lower_of_norm_ne {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (logDerivConst : PadicAlgCl p) (hConstNeZero : logDerivConst ≠ 0)
    (hst : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F logDerivConst * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (g : F) (hg : g ≠ 0) (P0 polyQ2 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z polyQ2 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsStrictlyDominant P0 ‖ρ‖ k) (hQ : IsStrictlyDominant polyQ2 ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ) ≠ 0 ∧
      Real.log (‖logDerivConst‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        size2 (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have hValNeZero : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have hMTauNe : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have hRhoNeZero9 : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.ultrametric2 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (hValNeZero _ (hι _ hRhoNeZero9))] at h1
    exact h1
  have hZNeZero : z ≠ 0 := fun h0 =>
    hValNeZero _ (hι _ hRhoNeZero9) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have hIota := hι logDerivConst hConstNeZero
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F logDerivConst * z) - 1 := ⟨_, rfl⟩
  have hEpsLt : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F logDerivConst * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have hValDz : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε hEpsLt, mul_one, hzρ]
  have hValOne43 : H.v 0 ρ (g * aeval z polyQ2 / aeval z P0) = 1 := by
    have e : g * aeval z polyQ2 / aeval z P0 = 1 + (g * aeval z polyQ2 / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have hP0zNe : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at hValOne43
    exact zero_ne_one hValOne43
  have hDenomNe : aeval z polyQ2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at hValOne43
    exact zero_ne_one hValOne43
  obtain ⟨n, hn⟩ := (ray_aeval_eq_max_term H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (ray_aeval_eq_max_term H ρ hρ polyQ2).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (polyQ2.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have hValGEq : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (hValNeZero _ hP0zNe)] at hValOne43
    rw [eq_div_iff (hValNeZero _ hDenomNe), hValOne43]
  have hg0 : H.v 0 ρ g ≠ 0 := hValNeZero g hg
  have hCgNeZero : cg ≠ 0 := fun h0 => hg0 (by rw [hValGEq, h0, map_zero, map_zero])
  obtain ⟨t0, hT0Pos, hT0Lt⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have htNe24 : t0 ≠ 0 := norm_pos_iff.1 hT0Pos
  have hValT0Lt : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := ray_const_strict_mono H 0 ρ t0 1 (by rw [norm_one]; exact hT0Lt.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have hValT0Lt2 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    ray_const_strict_mono H 0 ρ _ _ (hT0Lt.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero hCgNeZero htNe24)
  rw [map_mul, map_mul, ← hValGEq] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left hValT0Lt (zero_lt_iff.2 hg0))
  have hValEq72 : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← hValEq72, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have hBetaR : β * r = g - r := by
    rw [hβ]
    field_simp
  have hValBetaLt : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← hBetaR, map_mul, ← hValEq72, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have hValBetaLtOne : H.v 0 ρ β < 1 := hValBetaLt.trans hValT0Lt
  have hValBetaLtM : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := hValBetaLt.trans hValT0Lt2
  have hValOnePlus : H.v 0 ρ (1 + β) = 1 := hv1 β hValBetaLtOne
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have hRatioNear : H.v 0 ρ (aeval z P * aeval z polyQ2 / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z polyQ2 / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z polyQ2 / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, hValOnePlus, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs hValBetaLtOne)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨hLowerA, hLowerB⟩ := euler_ratio_dim_lower_of_approx H ρ hρ P0 polyQ2 P Q k k' hP hQ hPz hQz hRatioNear τ (hm ▸ hτ')
  rw [← hm] at hLowerB
  obtain ⟨logDerivRatio, hLogDerivDef⟩ : ∃ logDerivRatio : F, logDerivRatio = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← hLogDerivDef] at hLowerA hLowerB
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ) := by
    rw [le_iff_dim_le_of_order_zero (hValNeZero _ (hι _ hMTauNe)) (hValNeZero _ hLowerA) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact hLowerB
  have hValTauLe : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    ray_const_le_of_norm_le H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have hValLe : H.v 0 ρ logDerivRatio ≤ H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ logDerivRatio = H.v 0 ρ ((logDerivRatio - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (hValTauLe.trans hXm)
  have hDrr : D r / r = algebraMap (PadicAlgCl p) F logDerivConst * (1 + ε) * logDerivRatio := by
    rw [hr, hLogDerivDef, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have hOnePlusNe : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hValOnePlus
    exact zero_ne_one hValOnePlus
  have hLogDerivG : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ) =
      algebraMap (PadicAlgCl p) F logDerivConst * (logDerivRatio - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F logDerivConst * ε * logDerivRatio + D β / (1 + β)) := by
    rw [hLogDerivG, hDrr, map_mul]
    ring
  have hValSubNe : H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ) ≠ 0 := hValNeZero _ hLowerA
  have hKappaValPos : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst) := zero_lt_iff.2 (hValNeZero _ hIota)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * ε * logDerivRatio) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * (logDerivRatio - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hKappaValPos
    calc H.v 0 ρ ε * H.v 0 ρ logDerivRatio ≤ H.v 0 ρ ε * H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left hValLe zero_le'
      _ < 1 * H.v 0 ρ (logDerivRatio - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right hEpsLt (zero_lt_iff.2 hValSubNe)
      _ = _ := one_mul _
  have hBetaTermLt : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * (logDerivRatio - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, hValOnePlus, div_one, map_mul]
    have hlip := H.derivBound7 0 ρ hρ β
    rw [map_mul, hValDz] at hlip
    have hRhoValPos : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (hValNeZero _ (hι _ hRhoNeZero9))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hRhoValPos
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (hValBetaLtM.trans_le hXm) hKappaValPos
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * ε * logDerivRatio + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * (logDerivRatio - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 hBetaTermLt)
  have hValDiffEq : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F logDerivConst * (logDerivRatio - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have hDiffNeZero : D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at hValDiffEq
    exact mul_ne_zero (hValNeZero _ hIota) hValSubNe hValDiffEq.symm
  refine ⟨hDiffNeZero, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (logDerivConst * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ)) := by
    rw [hValDiffEq, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [le_iff_dim_le_of_order_zero (hValNeZero _ (hι _ (mul_ne_zero hConstNeZero hMTauNe))) (hValNeZero _ hDiffNeZero) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem norm_prime_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_den_lt_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem pow_num_lt_iff_lt_log (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem exists_norm_between2 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hLogPPos : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hRatioLt4, hQLt⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hLogPPos).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, norm_prime_eq_inv, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_den_lt_iff_log_lt p q x hx]
    exact (div_lt_iff₀ hLogPPos).1 hRatioLt4
  · rw [hnorm, pow_num_lt_iff_lt_log p q y hy]
    exact (lt_div_iff₀ hLogPPos).1 hQLt

theorem mul_pow_eq_mul_pow_mul_ratio_pow (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem exists_dominant_indices_both_sides {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → IsStrictlyDominant P r k) ∧
      (∀ r, s - ε < r → r < s → IsStrictlyDominant P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have hNonzero : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' hNonzero (fun n => f n s) with hM
  set maxSet := P.support.filter (fun n => f n s = M) with hxLt
  have hNonempty9 : maxSet.Nonempty := by
    obtain ⟨n, hn, hnMax⟩ := Finset.exists_mem_eq_sup' hNonzero (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hnMax.symm⟩⟩
  set k := maxSet.max' hNonempty9 with hkDef2
  set k₂ := maxSet.min' hNonempty9 with hK2Def
  have hKMem2 : k ∈ maxSet := Finset.max'_mem _ _
  have hK2Mem2 : k₂ ∈ maxSet := Finset.min'_mem _ _
  have hkSupp : k ∈ P.support := (Finset.mem_filter.mp hKMem2).1
  have hK2Support : k₂ ∈ P.support := (Finset.mem_filter.mp hK2Mem2).1
  have hfkEq : f k s = M := (Finset.mem_filter.mp hKMem2).2
  have hK2Eq2 : f k₂ s = M := (Finset.mem_filter.mp hK2Mem2).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have hfOutside : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have hPos72 : 0 < M := hfkEq ▸ hpos k hkSupp s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have hEvBelow : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [hfkEq]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [hK2Eq2]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEvBelow
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 hrLt6 n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hnMax : f n s = M
      · have hnCompare : n < k := lt_of_le_of_ne
          (Finset.le_max' maxSet n (Finset.mem_filter.mpr ⟨hn, hnMax⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff n‖ r s hs0 n
        have e2 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, hnMax, hfkEq]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 hnCompare) hPos72
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hnMax
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [hfOutside n hn r]
      exact hpos k hkSupp r hr0
  · intro r hr1 hrLt6 n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hnMax : f n s = M
      · have hnCompare : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le maxSet n (Finset.mem_filter.mpr ⟨hn, hnMax⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr hrLt6
        have e1 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff n‖ r s hs0 n
        have e2 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, hnMax, hK2Eq2]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 hnCompare) hPos72
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hnMax
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [hfOutside n hn r]
      exact hpos k₂ hK2Support r hr0

theorem dim_mul2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : size2 (γ * δ) = size2 γ + size2 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aeval_ne_zero_of_ratio_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 polyQ2 : (PadicAlgCl p)[X])
    (hs : v (g * aeval z polyQ2 / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z polyQ2 ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem dim_aeval_of_strictly_dominant {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : IsStrictlyDominant P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ size2 (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have hRhoNeZero9 : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ hRhoNeZero9)
  obtain ⟨hle, n, hn⟩ := ray_aeval_eq_max_term H ρ hρ P
  have hValTermKNe : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra hNonzero
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact hValTermKNe (le_antisymm h1 zero_le')
    have hValTermNNe : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [le_iff_dim_le_of_order_zero hValTermKNe hValTermNNe (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n hNonzero) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => hValTermKNe (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 hRhoNeZero9)), Real.log_pow]

theorem ray_dim_of_ratio_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (g : F) (P0 polyQ2 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z polyQ2 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsStrictlyDominant P0 ‖ρ‖ k) (hQ : IsStrictlyDominant polyQ2 ‖ρ‖ k') :
    size2 (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖polyQ2.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := dim_aeval_of_strictly_dominant H ρ hρ P0 k hP
  obtain ⟨hQNeZero23, hQl⟩ := dim_aeval_of_strictly_dominant H ρ hρ polyQ2 k' hQ
  have h1 : H.v 0 ρ (g * aeval z polyQ2 / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z polyQ2 / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have hValP3 : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have hQValNe : H.v 0 ρ (aeval z polyQ2) ≠ 0 := (Valuation.ne_zero_iff _).2 hQNeZero23
  rw [map_div₀, map_mul, div_eq_one_iff_eq hValP3] at h1
  have hgValNeZero : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact hValP3 h1.symm
  have h3 := congrArg size2 h1
  rw [dim_mul2 hgValNeZero hQValNe] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem exists_dominant_pair_near_boundary {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 polyQ2 : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : polyQ2 ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      IsStrictlyDominant P0 ‖ρ‖ k ∧ IsStrictlyDominant polyQ2 ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨epsP, he1, -, hFourth10, -, hSixthP, -⟩ := exists_dominant_indices_both_sides P0 hP ‖c‖ hc0
    obtain ⟨epsQ, hSecondPos5, -, hFourthQ, -, hSixth7, -⟩ := exists_dominant_indices_both_sides polyQ2 hQ ‖c‖ hc0
    refine ⟨hFourth10, hFourthQ, fun θ hθ => ?_⟩
    have hMaxPos : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hMaxLtOne : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have hCLtDiv : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ hMaxPos]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + epsP) (‖c‖ + epsQ)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 hCLtDiv)
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, hBoundLo, hNormLt15⟩ := h2
    have hRhoNeZero9 : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoNeZero9, hBoundLo, ?_⟩, ?_, ?_, hSixthP _ h1 ha, hSixth7 _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ hRhoNeZero9]
      rw [lt_div_iff₀ hMaxPos] at hNormLt15
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one hRhoNeZero9]
      exact h1
  · obtain ⟨epsP, he1, hThird18, -, hFourth10, -, hSixthP⟩ := exists_dominant_indices_both_sides P0 hP 1 one_pos
    obtain ⟨epsQ, hSecondPos5, hE2Eq, -, hFourthQ, -, hSixth7⟩ := exists_dominant_indices_both_sides polyQ2 hQ 1 one_pos
    refine ⟨hFourth10, hFourthQ, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - epsP) (1 - epsQ)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - epsP) (1 - epsQ)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨hLowerBound, hNormLt15⟩, ha, hb'⟩ := h1
    have hRhoNeZero9 : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt hNormLt15
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoNeZero9, h2, ?_⟩, ?_, ?_,
      hSixthP _ (by linarith) h2, hSixth7 _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact hNormLt15
    · simpa using hLowerBound
    · simpa using h2

theorem germ_dim_lower_of_ray_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 polyQ2 : (PadicAlgCl p)[X])
    (hs : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (g * aeval z polyQ2 / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, AdmissibleRadius c 0 ρ → ∀ k k' : ℕ, IsStrictlyDominant P0 ‖ρ‖ k → IsStrictlyDominant polyQ2 ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ size2 (H.v 0 ρ x))
    (hq : q (if b then secondaryOrder (w g) else -secondaryOrder (w g))) :
    x ≠ 0 ∧ L (if b then secondaryOrder (w g) else -secondaryOrder (w g)) ≤ size2 (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨radius26, hRhoNeZero9⟩ : ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨boundG, hBoundG⟩ := aeval_ne_zero_of_ratio_approx (H.v 0 radius26) z g P0 polyQ2 (hs radius26 hRhoNeZero9)
  have hP0 : P0 ≠ 0 := fun h => boundG (by rw [h, map_zero])
  have hQNeZero23 : polyQ2 ≠ 0 := fun h => hBoundG (by rw [h, map_zero])
  obtain ⟨k, k', hKSpec⟩ := exists_dominant_pair_near_boundary c hc1 b hw.1 P0 polyQ2 hP0 hQNeZero23
  obtain ⟨r, hr1, hValEq72⟩ := hw.2 g hg
  obtain ⟨pointOne, hA1, he1, hThird18, hP1, hQ1⟩ := hKSpec r hr1
  obtain ⟨pointTwo, hA2, hSecondPos5, hE2Eq, hP2, hQ2⟩ := hKSpec _ hThird18
  have hG1 := hValEq72 pointOne hA1 he1
  have G2 := hValEq72 pointTwo hA2 (he1.trans hSecondPos5)
  have L1 := ray_dim_of_ratio_approx H.toHypotheses2 pointOne hA1 g P0 polyQ2 (hs pointOne hA1) k k' hP1 hQ1
  have L2 := ray_dim_of_ratio_approx H.toHypotheses2 pointTwo hA2 g P0 polyQ2 (hs pointTwo hA2) k k' hP2 hQ2
  have hIdxDiffEq : ((k : ℤ) - k') = (if b then secondaryOrder (w g) else -secondaryOrder (w g)) := by
    have hp1 : 0 < ‖pointOne‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖pointTwo‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at hG1 G2 hSecondPos5 ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at hG1
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖pointTwo‖ < ‖pointOne‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at hSecondPos5
      have hl : Real.log ‖pointTwo‖ < Real.log ‖pointOne‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + secondaryOrder (w g)) * (Real.log ‖pointOne‖ - Real.log ‖pointTwo‖) = 0 := by
        linear_combination (hG1 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(secondaryOrder (w g) : ℝ))
      · linarith
    · simp only [if_true] at hG1 G2 hSecondPos5 ⊢
      have hl : Real.log ‖pointOne‖ < Real.log ‖pointTwo‖ := Real.log_lt_log hp1 hSecondPos5
      have h0 : ((k : ℝ) - k' - secondaryOrder (w g)) * (Real.log ‖pointOne‖ - Real.log ‖pointTwo‖) = 0 := by
        linear_combination (hG1 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (secondaryOrder (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [hIdxDiffEq]; exact hq
  have hx0 : x ≠ 0 := (hL pointOne hA1 k k' hP1 hQ1 hq').1
  refine ⟨hx0, ?_⟩
  rw [← hIdxDiffEq]
  obtain ⟨bound0, hFiberLe, hFiberSpec2⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (secondaryOrder (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - size2 (w x) with hδ
  have hNonneg77 : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hExpLt5 : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, hRhoLeOne, hP, hQ⟩ := hKSpec (max bound0 (Real.exp (-(δ / (|B| + 1)))))
    (max_lt hFiberLe hExpLt5)
  rw [max_lt_iff] at he
  have hNormSelPos : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have hLogNeg : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg hNormSelPos hRhoLeOne
  have hLogGt : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt hNormSelPos).2 he.2
  have hSpecRho2 := hFiberSpec2 ρ hA he.1
  have hLRho := (hL ρ hA k k' hP hQ hq').2
  rw [hSpecRho2] at hLRho
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg hLogNeg, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ size2 (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact hLRho
  linarith

theorem germ_dim_const_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have hNonzero : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ hNonzero
  have hNormCLt : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 hNormCLt) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have hMaxPos3 : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 hNormCLt
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min hNormCLt (by rw [lt_div_iff₀ hMaxPos3]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have hRhoPos2 : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoPos2, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ hMaxPos3] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ hRhoPos2]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end rat_restricts_of_param_ne_zero
theorem rat_restricts_of_param_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.assign e).1 ≠ 0) : IsLogDerivativeCompatible (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.assign e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨logDerivConst, hConstNeZero, hst⟩ := A.one4 i
  have hst' : ∀ a ρ, AdmissibleRadius (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F logDerivConst * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      size2 ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => rat_restricts_of_param_ne_zero.germ_dim_const_eq_log_norm (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ) ≠ 0 ∧
      Real.log (‖logDerivConst‖ * max ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        size2 ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, polyQ2, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then secondaryOrder ((A.S e.1).w e.2 g) else -secondaryOrder ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := rat_restricts_of_param_ne_zero.germ_dim_lower_of_ray_bounds (A.H i) b _ hW g hg P0 polyQ2 (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (logDerivConst * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖logDerivConst‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => rat_restricts_of_param_ne_zero.log_deriv_dim_lower_of_norm_ne (A.H i).toHypotheses2 logDerivConst hConstNeZero hst' ρ hρ g hg
        P0 polyQ2 (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨logDerivConst, hConstNeZero, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : secondaryOrder ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have hOrderCastNe : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hOrderCastNe
    obtain ⟨hNonzero, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNonzero hle
    have e1 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F logDerivConst =
        algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst) := by
      rw [map_mul, map_intCast]
    have hProdNeZero12 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst ≠ 0 := mul_ne_zero hOrderCastNe hConstNeZero
    rw [e1, rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 hProdNeZero12) hNonzero, hconst _ hProdNeZero12, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hKappaNe : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have hNormIntEq : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / logDerivConst‖ := by
      by_contra hNonzero
      obtain ⟨hx, hle⟩ := hbound g hg (κ / logDerivConst) hNonzero
      rw [mul_div_cancel₀ _ hConstNeZero] at hx hle
      have hle' : (A.S e.1).projectedUnitValuation (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).projectedUnitValuation (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hKappaNe hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖logDerivConst‖ * ‖κ / logDerivConst‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hConstNeZero)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hOrderCastNe : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hNormIntEq
      exact div_ne_zero hκ' hConstNeZero hNormIntEq
    have hProdNeZero12 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst ≠ 0 := mul_ne_zero hOrderCastNe hConstNeZero
    have hnorm : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst‖ = ‖κ‖ := by
      rw [norm_mul, hNormIntEq, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hConstNeZero)]
    have e1 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F logDerivConst =
        algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * logDerivConst)
        ≠ 0 := (_root_.map_ne_zero _).2 hProdNeZero12
    rw [e1]
    apply le_antisymm
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hm0 hKappaNe, hconst _ hProdNeZero12, hconst _ hκ', hnorm]
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hKappaNe hm0, hconst _ hProdNeZero12, hconst _ hκ', hnorm]

theorem valuation_order_div4 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem order_neg_of_dim_zero_of_one_lt (x : Γ) (h0 : size2 x = 0) (h1 : 1 < x) : secondaryOrder x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem exists_pos_order_of_deriv_div_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hF : RegularDerivationWithConstantKernel D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, InOpenDiscOrAnnulus (A.c i) a ∧ 0 < secondaryOrder ((A.H i).u a (g / h)) ∧
      (secondaryOrder ((A.H i).u a g) ≠ 0 ∨ secondaryOrder ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, IsGeometricValuation (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have hOrderNe : secondaryOrder (u (h / g)) ≠ 0 := (order_neg_of_dim_zero_of_one_lt _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, hOrderNe⟩
  refine ⟨i, a, ha, ?_⟩
  have hWitness := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := order_neg_of_dim_zero_of_one_lt _ (hWitness.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValOne43 : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, valuation_order_div4 _ _ hValOne43 hg0] at hneg
  rw [map_div₀, valuation_order_div4 _ _ hg0 hValOne43]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem finite_exceptional_charts {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, InOpenDiscOrAnnulus (A.c j) a ∧ ∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun pair : A.V × Bool =>
      (A.assign ⟨pair.1, (A.two pair.1).choose pair.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.compat17 j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.assign ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, InOpenDiscOrAnnulus (A.c i) a ∧ secondaryOrder ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.minimal3 g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
