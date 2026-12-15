/- Reading edition
Realizes the Galois action on p-torsion as a matrix subgroup and derives Cartan normalizer
or invariant line conclusions from trace-zero matrices preserved up to sign.
-/

module
public import P.Consequences.E.ExceptionalPrimeHeightRadicalReductions

@[expose] public section

namespace ArithmeticResults.TorsionImageBounds

open StatementData IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem log_ge_138_of_two_pow_200_le (p : ℕ) (hp : (2 : ℝ) ^ 200 ≤ p) : 138 ≤ log p := by
  have h2 : (0 : ℝ) < 2 ^ 200 := by positivity
  have h := Real.log_le_log h2 hp
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem ht_1728_le_log : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : (1728 : F) = ∑ _i ∈ Finset.range 1728, (1 : F) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  have h := Height.logHeight₁_sum_le (Finset.range 1728) (fun _ => (1 : F))
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range,
    NumberField.totalWeight_eq_finrank] at h
  rw [← hs] at h
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at h
  linarith

theorem height_j_le_of_c4_or_c6_zero (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : (2 : ℝ) ^ 200 ≤ p) (hc : W.c₄ = 0 ∨ W.c₆ = 0) : ht (jInv2 W) ≤ log p ^ 21 := by
  have hL := log_ge_138_of_two_pow_200_le p hp
  have hLogPLePow : log p ≤ log p ^ 21 := by
    calc log p = log p ^ 1 := (pow_one _).symm
      _ ≤ log p ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rcases hc with hc | hc
  · have : jInv2 W = 0 := by simp [jInv2, hc]
    rw [this]
    unfold ht
    rw [Height.logHeight₁_zero, zero_div]
    linarith
  · have hj : jInv2 W = 1728 := by
      have hr := W.c_relation
      rw [hc] at hr
      unfold jInv2
      rw [div_eq_iff hΔ]
      linear_combination -hr
    rw [hj]
    have h1 := ht_1728_le_log (F := F)
    have h2 : log (1728 : ℝ) ≤ log p := by
      apply Real.log_le_log (by norm_num)
      calc (1728 : ℝ) ≤ 2 ^ 200 := by norm_num
        _ ≤ p := hp
    linarith

def doubleExp (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem threshold_eq_doubleExp_2170 : exceptionalPrimeThreshold = doubleExp 2170 := rfl

theorem two_pow_2000_le_double_exp (k : ℕ) (hk : 11 ≤ k) : 2 ^ 2000 ≤ doubleExp k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

theorem huge_prime_threshold_eq_double_exp : hugePrimeThreshold = doubleExp 160 := rfl

theorem double_exp_mono {a b : ℕ} (h : a ≤ b) : doubleExp a ≤ doubleExp b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem huge_prime_threshold_le_threshold : hugePrimeThreshold ≤ exceptionalPrimeThreshold := by
  rw [huge_prime_threshold_eq_double_exp, threshold_eq_doubleExp_2170]
  exact double_exp_mono (by norm_num)

theorem log_and_pow_lower_bounds_of_threshold_le (p : ℕ) (hp : exceptionalPrimeThreshold ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ exceptionalPrimeThreshold :=
    threshold_eq_doubleExp_2170 ▸ two_pow_2000_le_double_exp 2170 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

omit [NumberField F] in
theorem galois_action_mul (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction W (σ * τ) P = galoisAction W σ (galoisAction W τ P) := by
  cases P <;> rfl

omit [NumberField F] in
theorem galois_action_one (W : WeierstrassCurve F) (P : GeometricPoints W) :
    galoisAction W 1 P = P := by
  cases P <;> rfl

omit [NumberField F] in
theorem galois_action_inv_cancel (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction W σ⁻¹ (galoisAction W σ P) = P := by
  rw [← galois_action_mul, inv_mul_cancel, galois_action_one]

theorem modulus_smul_vector_eq_zero2 (p : ℕ) (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

omit [NumberField F] in
theorem exists_matrix_galois_action_on_basis (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ v, galoisAction W σ (e v) = e (M *ᵥ v) := by
  have hex : ∀ v, ∃ w, e w = galoisAction W σ (e v) := by
    intro v
    obtain ⟨w, hw⟩ := he.2 (galoisAction W σ (e v)) (by
      rw [← map_nsmul, ← map_nsmul, modulus_smul_vector_eq_zero2, map_zero, map_zero])
    exact ⟨w, hw⟩
  choose f hf using hex
  let fa : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := he.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun v w => he.1 (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (fa.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf v).symm

omit [NumberField F] in
theorem exists_galois_image_subgroup (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e) :
    ∃ G : Subgroup (GL (Fin 2) (ZMod p)),
      (∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v)) ∧
      ∀ g ∈ G, ∃ σ, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v) := by
  let S : Set (GL (Fin 2) (ZMod p)) :=
    {g | ∃ σ, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v)}
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, fun v => ?_⟩
    rw [galois_action_mul, hτ, hσ, Units.val_mul, Matrix.mulVec_mulVec]
  have hOneMemS : (1 : GL (Fin 2) (ZMod p)) ∈ S := ⟨1, fun v => by rw [galois_action_one, Units.val_one,
    Matrix.one_mulVec]⟩
  have hinv : ∀ a, a ∈ S → a⁻¹ ∈ S := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v => ?_⟩
    have h := hσ ((a⁻¹ : GL (Fin 2) (ZMod p)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    rw [← h, galois_action_inv_cancel]
  refine ⟨{ carrier := S, mul_mem' := hmul _ _, one_mem' := hOneMemS, inv_mem' := hinv _ },
    fun σ => ?_, fun g hg => hg⟩
  obtain ⟨M, hM⟩ := exists_matrix_galois_action_on_basis W p e he σ
  obtain ⟨N, hN⟩ := exists_matrix_galois_action_on_basis W p e he σ⁻¹
  have hMN : M * N = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hM, ← hN,
      Matrix.one_mulVec, ← galois_action_mul, mul_inv_cancel, galois_action_one]
  have hNM : N * M = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hN, ← hM,
      Matrix.one_mulVec, galois_action_inv_cancel]
  exact ⟨⟨M, N, hMN, hNM⟩, ⟨σ, hM⟩, hM⟩

omit [NumberField F] in
theorem cartan_image_of_nonsplit_matrix (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0)
    (hIndexJ : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1))
    (hns : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0) : HasCartanNormalizerImage W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [Matrix.trace_transpose, hJt], fun a => by
    rw [Matrix.det_transpose]; exact hns a⟩, fun σ => ?_⟩
  obtain ⟨g, hg, hσ⟩ := hG σ
  rcases hIndexJ g hg with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_one, one_smul]
    exact congrArg (fun M => e (M *ᵥ a)) hc
  · refine ⟨-1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_neg, Units.val_one, neg_smul, one_smul, ← map_neg,
      ← Matrix.neg_mulVec]
    exact congrArg (fun M => e (M *ᵥ a)) hc

omit [NumberField F] in
theorem stable_torsion_line_of_eigenvector (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (hvFirst : v ≠ 0)
    (hWitness : ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) :
    addOrderOf (e v) = p ∧ ∀ σ, galoisAction W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  have hv1 : p • v = 0 := modulus_smul_vector_eq_zero2 p v
  refine ⟨?_, fun σ => ?_⟩
  · rw [addOrderOf_injective e he.1]
    exact addOrderOf_eq_prime hv1 hvFirst
  · obtain ⟨g, hg, hσ⟩ := hG σ
    obtain ⟨c, hc⟩ := hWitness g hg
    rw [hσ, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

theorem det_eq_zero_of_common_kernel {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M ≠ 0) (v w : Fin 2 → K) (hWitness : M *ᵥ v = 0) (hw : M *ᵥ w = 0) :
    v 0 * w 1 - v 1 * w 0 = 0 := by
  have hvFirst := congrFun hWitness 0
  have hv1 := congrFun hWitness 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hvFirst hv1 hw0 hw1
  by_contra hD
  have hMTopLeftZero : M 0 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * hvFirst - v 1 * hw0 :
    M 0 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have hMTopRightZero : M 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw0 - w 0 * hvFirst :
    M 0 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have hMBottomLeftZero : M 1 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * hv1 - v 1 * hw1 :
    M 1 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have hMBottomRightZero : M 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw1 - w 0 * hv1 :
    M 1 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  apply hM
  ext i j
  fin_cases i <;> fin_cases j
  exacts [hMTopLeftZero, hMTopRightZero, hMBottomLeftZero, hMBottomRightZero]

theorem exists_smul_of_det_eq_zero3 {K : Type} [Field K] (v w : Fin 2 → K) (hWitness : v ≠ 0)
    (hD : v 0 * w 1 - v 1 * w 0 = 0) : ∃ c : K, w = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hWitness (by ext i; fin_cases i <;> simp [h0, h1])
    have hw0 : w 0 = 0 := by
      have : v 1 * w 0 = 0 := by rw [h0] at hD; linear_combination -hD
      exact (mul_eq_zero.mp this).resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i <;> simp [h0, hw0, h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hD

omit [NumberField F] in
theorem exists_torsion_pair_of_split_matrix (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hFiveLe8 : 5 ≤ p)
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0) (hDetNe75 : J.det ≠ 0)
    (hIndexJ : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) (a : ZMod p)
    (ha : a ^ 2 + J.det = 0) :
    ∃ T : Fin 2 → GeometricPoints W, (∀ i, addOrderOf (T i) = p) ∧
      T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
      (∀ σ i, ∃ j, galoisAction W σ (T i) ∈ AddSubgroup.zmultiples (T j)) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : GeometricPoints W, p • R = 0 → (galoisAction W (τ ^ 3) R).xRep = R.xRep) →
          galoisAction W τ (T 0) ∈ AddSubgroup.zmultiples (T 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hDetNe75
    simpa using ha
  rw [Matrix.trace_fin_two] at hJt
  have hDetFin : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have key : ∀ (b : ZMod p) (w : Fin 2 → ZMod p),
      (J - b • 1) *ᵥ w = J *ᵥ w - b • w := by
    intro b w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hDetSubScalarZero : ∀ b : ZMod p, b ^ 2 = a ^ 2 → (J - b • 1).det = 0 := by
    intro b hb
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination ha + hb - b * hJt - hDetFin
  have hSubScalarNeZero : ∀ b : ZMod p, b ≠ 0 → J - b • 1 ≠ 0 := by
    intro b hb h
    have hEntryZeroZero := congrFun (congrFun h 0) 0
    have hBottomRightEq := congrFun (congrFun h 1) 1
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, Matrix.zero_apply, sub_eq_zero] at hEntryZeroZero hBottomRightEq
    rw [hEntryZeroZero, hBottomRightEq] at hJt
    exact mul_ne_zero h2 hb (by linear_combination hJt)
  have hKernelVectors : ∀ b : ZMod p, b ≠ 0 → ∀ v w : Fin 2 → ZMod p, v ≠ 0 →
      J *ᵥ v = b • v → J *ᵥ w = b • w → ∃ c : ZMod p, w = c • v := by
    intro b hb v w hWitness hwSpec18 hJAux3
    exact exists_smul_of_det_eq_zero3 v w hWitness (det_eq_zero_of_common_kernel _ (hSubScalarNeZero b hb) v w
      (by rw [key, hwSpec18, sub_self]) (by rw [key, hJAux3, sub_self]))
  have hcontra : ∀ b : ZMod p, b ≠ 0 → ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      b • w ≠ -(b • w) := by
    intro b hb w hw h
    have h3 : (2 * b) • w = 0 := by
      rw [two_mul, add_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    rcases smul_eq_zero.mp h3 with h' | h'
    · exact mul_ne_zero h2 hb h'
    · exact hw h'
  obtain ⟨v1, hv1, hEigenVec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDetSubScalarZero a rfl)
  rw [key, sub_eq_zero] at hEigenVec
  obtain ⟨v2, hVTwoNeZero, hVTwoMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDetSubScalarZero (-a) (by ring))
  rw [key, sub_eq_zero] at hVTwoMulVecZero
  have hNegANeZero : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hAddOrderE : ∀ v : Fin 2 → ZMod p, v ≠ 0 → addOrderOf (e v) = p := by
    intro v hWitness
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime (by ext i; simp) hWitness
  have hmem : ∀ (c : ZMod p) (v : Fin 2 → ZMod p),
      e (c • v) ∈ AddSubgroup.zmultiples (e v) := by
    intro c v
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hcomm : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = J * g.1 → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) = g.1 *ᵥ (J *ᵥ w) := by
    intro g hg w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hg]
  have hanti : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = -(J * g.1) → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) =
        -(g.1 *ᵥ (J *ᵥ w)) := by
    intro g hg w
    have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← hg']
  have hGroupActionVectors : ∀ g ∈ G, ∀ (b : ZMod p) (v w : Fin 2 → ZMod p), b ≠ 0 → v ≠ 0 →
      w ≠ 0 → J *ᵥ v = b • v → J *ᵥ w = (-b) • w →
        (∃ c : ZMod p, g.1 *ᵥ v = c • v) ∨
          ∃ c : ZMod p, g.1 *ᵥ v = c • w := by
    intro g hg b v w hb hWitness hw hwSpec18 hJAux3
    rcases hIndexJ g hg with hc | hc
    · left
      exact hKernelVectors b hb v _ hWitness hwSpec18 (by rw [hcomm g hc, hwSpec18, Matrix.mulVec_smul])
    · right
      exact hKernelVectors (-b) (neg_ne_zero.mpr hb) w _ hw hJAux3
        (by rw [hanti g hc, hwSpec18, Matrix.mulVec_smul, neg_smul])
  refine ⟨![e v1, e v2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hAddOrderE v1 hv1
    · exact hAddOrderE v2 hVTwoNeZero
  · rintro ⟨n, hn⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
    rw [← map_zsmul] at hn
    have hWitness : v2 = (n : ZMod p) • v1 := by rw [Int.cast_smul_eq_zsmul]; exact (he.1 hn).symm
    apply hcontra a ha0 v2 hVTwoNeZero
    rw [← neg_smul, ← hVTwoMulVecZero, hWitness, Matrix.mulVec_smul, hEigenVec, smul_comm]
  · intro σ i
    obtain ⟨g, hg, hσ⟩ := hG σ
    have h0 : ∃ j, galoisAction W σ (e v1) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases hGroupActionVectors g hg a v1 v2 ha0 hv1 hVTwoNeZero hEigenVec hVTwoMulVecZero with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
    have h1 : ∃ j, galoisAction W σ (e v2) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases hGroupActionVectors g hg (-a) v2 v1 hNegANeZero hVTwoNeZero hv1 hVTwoMulVecZero (by rw [neg_neg]; exact hEigenVec) with
        ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
    fin_cases i
    exacts [h0, h1]
  · intro τ hx
    obtain ⟨g, hg, hσ⟩ := hG τ
    change galoisAction W τ (e v1) ∈ AddSubgroup.zmultiples (e v1)
    rcases hIndexJ g hg with hc | hc
    · obtain ⟨c, hc'⟩ := hKernelVectors a ha0 v1 _ hv1 hEigenVec (by rw [hcomm g hc, hEigenVec, Matrix.mulVec_smul])
      rw [hσ, hc']
      exact hmem c v1
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, u = g.1 *ᵥ
          (g.1 *ᵥ (g.1 *ᵥ v1)) :=
        ⟨_, rfl⟩
      have hTauCubeAction : galoisAction W (τ ^ 3) (e v1) = e u := by
        rw [pow_three, galois_action_mul, galois_action_mul, hσ, hσ, hσ, hu]
      have hp1 : p • e v1 = 0 := by
        rw [← map_nsmul, show p • v1 = 0 by ext i; simp, map_zero]
      have hx1 := hx (e v1) hp1
      rw [hTauCubeAction, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hx1
      have hUEigenNegA : J *ᵥ u = -(a • u) := by
        rw [hu]
        simp only [hanti g hc, Matrix.mulVec_neg, neg_neg, hEigenVec, Matrix.mulVec_smul]
      rcases hx1 with h | h
      · rw [he.1 h] at hUEigenNegA
        exact hcontra a ha0 v1 hv1 (hEigenVec ▸ hUEigenNegA)
      · rw [he.1 h, Matrix.mulVec_neg, hEigenVec, smul_neg, neg_neg] at hUEigenNegA
        exact hcontra a ha0 v1 hv1 hUEigenNegA.symm

end ArithmeticResults.TorsionImageBounds
