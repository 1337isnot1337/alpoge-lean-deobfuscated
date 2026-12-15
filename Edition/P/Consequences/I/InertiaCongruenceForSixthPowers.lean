/- Reading edition
Combines nonarchimedean product congruences with the iterated Galois action on
x-coordinates to compare curve expressions at P and c⁶ • P.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma abs_mul_sub_mul_lt_one {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (hWitness : IsNonarchimedean v) {a b c d : L} (ha : v a ≤ 1) (hd : v d ≤ 1)
    (hab : v (a - b) < 1) (hcd : v (c - d) < 1) : v (a * c - b * d) < 1 := by
  have h1 : v (a * (c - d)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) ha) hcd
  have h2 : v ((a - b) * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) hd) hab
  have h : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [h]
  exact lt_of_le_of_lt (hWitness _ _) (max_lt h1 h2)

private lemma abs_le_one_of_sub_lt_one {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (hWitness : IsNonarchimedean v) {a b : L} (hb : v b ≤ 1) (hab : v (a - b) < 1) : v a ≤ 1 := by
  have h : a = (a - b) + b := by ring
  rw [h]
  exact (hWitness _ _).trans (max_le hab.le hb)

private lemma inertia_congruence_pow {F L : Type} [Field F] [Field L] [Algebra F L]
    {v : AbsoluteValue L ℝ} (hWitness : IsNonarchimedean v) {σ : L ≃ₐ[F] L}
    (hσ : ∀ x, v x ≤ 1 → v (σ x - x) < 1) (n : ℕ) :
    ∀ x, v x ≤ 1 → v ((σ ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := hσ x hx
    have h2 : v (σ x) ≤ 1 := abs_le_one_of_sub_lt_one hWitness hx h1
    rw [pow_succ, AlgEquiv.mul_apply]
    have h : (σ ^ n) (σ x) - x = ((σ ^ n) (σ x) - σ x) + (σ x - x) := by ring
    rw [h]
    exact lt_of_le_of_lt (hWitness _ _) (max_lt (ih _ h2) h1)

private lemma abs_prod_sub_pow_lt_one {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (hWitness : IsNonarchimedean v) {f : ℕ → L} {b : L} (hb : v b ≤ 1)
    (hf : ∀ j, v (f j - b) < 1) (n : ℕ) :
    v (∏ j ∈ Finset.range n, f j - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hValPowLe : v (b ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (v.nonneg _) hb
    exact abs_mul_sub_mul_lt_one hWitness (abs_le_one_of_sub_lt_one hWitness hValPowLe ih) hb ih (hf n)

open scoped Classical in
private lemma xRep_galoisAction {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    (galoisAction W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some x y h => rfl

open scoped Classical in
private lemma x_rep_pow_smul_eq_galois_pow {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) (c : ℤ)
    (hP : galoisAction W σ P = c • P) (n : ℕ) :
    ((c ^ n) • P).xRep 0 = (σ ^ n) (P.xRep 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (c ^ (n + 1)) • P = galoisAction W σ ((c ^ n) • P) := by
      rw [map_zsmul, hP, smul_smul, ← pow_succ]
    rw [h, xRep_galoisAction, ih, pow_succ', AlgEquiv.mul_apply]

open scoped Classical in
theorem sixth_power_inertia_congruence : InertiaScalarSixthPowerCongruence := by
  intro F _ _ W v δ p σ P c hWitness hΔ _ _ _ hδ hσ hP hX
  set W' := W.baseChange (AlgebraicClosure F) with hW'
  have hDiscMap : W'.Δ = algebraMap F _ W.Δ := by simp [W', WeierstrassCurve.baseChange]
  have hb₂ : W'.b₂ = algebraMap F _ W.b₂ := by simp [W', WeierstrassCurve.baseChange]
  have hDeltaPowNe : δ ^ 12 ≠ 0 := by
    rw [hδ, hDiscMap]
    exact (map_ne_zero _).mpr hΔ
  have hDeltaSqNeZero : δ ^ 2 ≠ 0 := by
    intro h0
    apply hDeltaPowNe
    rw [show 12 = 2 * 6 by norm_num, pow_mul, h0, zero_pow (by norm_num)]
  set η := σ (δ ^ 2) / δ ^ 2 with hEtaDef2
  have hSigmaIter : ∀ n : ℕ, (σ ^ n) (δ ^ 2) = (∏ j ∈ Finset.range n, (σ ^ j) η) * δ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, show σ (δ ^ 2) = η * δ ^ 2 from
        (div_mul_cancel₀ _ hDeltaSqNeZero).symm, map_mul, ih, Finset.prod_range_succ]
      ring
  have hfix : σ (δ ^ 12) = δ ^ 12 := by rw [hδ, hDiscMap, AlgEquiv.commutes]
  have hEtaSix : η ^ 6 = 1 := by
    rw [hEtaDef2, div_pow, ← map_pow, ← pow_mul, show 2 * 6 = 12 from rfl, hfix, div_self hDeltaPowNe]
  have hη : v η ≤ 1 := by
    have h : v η ^ 6 = 1 := by rw [← map_pow, hEtaSix, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (by norm_num)).mp h).le
  have hu : v (∏ j ∈ Finset.range 6, (σ ^ j) η - 1) < 1 := by
    have h := abs_prod_sub_pow_lt_one hWitness hη (fun j ↦ inertia_congruence_pow hWitness hσ j η hη) 6
    rwa [hEtaSix] at h
  have hN : (σ ^ 6) (36 * P.xRep 0 + 3 * W'.b₂) =
      36 * ((c ^ 6) • P).xRep 0 + 3 * W'.b₂ := by
    rw [x_rep_pow_smul_eq_galois_pow W σ P c hP 6, hb₂, map_add, map_mul, map_mul, AlgEquiv.commutes,
      map_ofNat, map_ofNat]
  have hSigmaDeltaNe : (σ ^ 6) (δ ^ 2) ≠ 0 := (map_ne_zero _).mpr hDeltaSqNeZero
  have hNormalizedSmul : normalizedX W' δ ((c ^ 6) • P) =
      (σ ^ 6) (normalizedX W' δ P) * ∏ j ∈ Finset.range 6, (σ ^ j) η := by
    rw [show ∏ j ∈ Finset.range 6, (σ ^ j) η = (σ ^ 6) (δ ^ 2) / δ ^ 2 by
      rw [hSigmaIter, mul_div_cancel_right₀ _ hDeltaSqNeZero]]
    simp only [normalizedX]
    rw [map_div₀, hN]
    field_simp
  rw [hNormalizedSmul]
  have hStep := inertia_congruence_pow hWitness hσ 6 _ hX
  have h := abs_mul_sub_mul_lt_one hWitness (abs_le_one_of_sub_lt_one hWitness hX hStep) (by simp) hStep hu
  simpa using h

end ArithmeticResults
