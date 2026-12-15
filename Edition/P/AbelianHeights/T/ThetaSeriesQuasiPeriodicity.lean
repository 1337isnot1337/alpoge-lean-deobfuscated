/- Reading edition
Proves theta series with characteristics transform by a common nonzero factor under scaled
lattice shifts, by reindexing exponential terms, and shows periodic functions integrable
on a fundamental parallelotope are integrable on compacts.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaQuasiPeriodicity

open Complex Matrix MeasureTheory

variable {g M : ℕ}

private def thetaSummand3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_series_apply_eq_tsum (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) : thetaSeries M τ z c = ∑' n, thetaSummand3 M τ z c n :=
  rfl

private lemma exp_quadratic_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u m z B P : Fin g → ℂ) (k : ℤ) (hk : u ⬝ᵥ P - m ⬝ᵥ B = k) :
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B))) =
      exp (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z)) *
        exp (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B))) := by
  have hsym : m ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  have he : Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B)) =
      (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z) +
        (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B)))) + k * (2 * Real.pi * I) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (2 * Real.pi * I) * hk - (Real.pi * I) * hsym
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma dot_lattice_integer (hM : 0 < M) (c : ThetaCharacteristic g M) (n p q : Fin g → ℤ) :
    (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (M : ℂ) * p j) -
        (fun j => (M : ℂ) * q j) ⬝ᵥ (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, (M * n j * p j + (c.1 j : ℕ) * p j - q j * (c.2 j : ℕ)) : ℤ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma thetaTerm_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    thetaSummand3 M τ (z + scaledLatticeVector τ M p q) c n =
      exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
          2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)) *
        thetaSummand3 M τ z c (n + fun j => (M : ℤ) * q j) := by
  have h := exp_quadratic_shift hτ (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M)
    (fun j => (M : ℂ) * q j) z (fun j => ((c.2 j : ℕ) : ℂ) / M) (fun j => (M : ℂ) * p j) _
    (dot_lattice_integer hM c n p q)
  have hu : ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + fun j => (M : ℂ) * q j) =
      fun j => (((n + fun j => (M : ℤ) * q j) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hu] at h
  unfold thetaSummand3 scaledLatticeVector
  convert h using 3

theorem thetaSeries_quasiPeriodic {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) :
    ∃ E : ℂ, E ≠ 0 ∧ ∀ c : ThetaCharacteristic g M,
      thetaSeries M τ (z + scaledLatticeVector τ M p q) c = E * thetaSeries M τ z c := by
  refine ⟨exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)), exp_ne_zero _, fun c => ?_⟩
  rw [theta_series_apply_eq_tsum, theta_series_apply_eq_tsum]
  simp_rw [thetaTerm_shift hτ hM p q z c]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (fun j => (M : ℤ) * q j)).tsum_eq (thetaSummand3 M τ z c)

private def periodLinearMap4 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun realCoords := (fun j => (realCoords.1 j : ℂ)) + τ *ᵥ fun j => (realCoords.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma period_linear_map_apply (τ : Matrix (Fin g) (Fin g) ℂ)
    (realCoords : (Fin g → ℝ) × (Fin g → ℝ)) :
    periodLinearMap4 τ realCoords = (fun j => (realCoords.1 j : ℂ)) + τ *ᵥ fun j => (realCoords.2 j : ℂ) :=
  rfl

private lemma im_mul_vec_of_real (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma period_linear_map_injective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    Function.Injective (periodLinearMap4 τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have hImMulZero : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [period_linear_map_apply, im_mul_vec_of_real] using this
    simp [hImMulZero] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [period_linear_map_apply, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma period_linear_map_surjective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    Function.Surjective (periodLinearMap4 τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (period_linear_map_injective hτ)

private lemma sub_floor_lattice_mem_period_parallelotope (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    periodLinearMap4 τ (x, y) - scaledLatticeVector τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ periodParallelotope τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [scaledLatticeVector, period_linear_map_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma floor_div_mem_Icc {M : ℕ} (hM : 0 < M) {t R : ℝ} (ht : |t| ≤ R) :
    ⌊t / M⌋ ∈ Set.Icc (-⌈R / M⌉) ⌈R / M⌉ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : -R / M ≤ t / M := div_le_div_of_nonneg_right (by linarith [neg_abs_le t]) hM'.le
  have h2 : t / M ≤ R / M := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hM'.le
  constructor
  · calc -⌈R / M⌉ = ⌊-(R / M)⌋ := Int.floor_neg.symm
      _ ≤ ⌊t / M⌋ := Int.floor_mono (by rw [neg_div] at h1; exact h1)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)

theorem lintegral_compact_lt_top_of_periodic {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ENNReal}
    (hper : ∀ p q, ∀ᵐ z, f (z + scaledLatticeVector τ M p q) = f z)
    (hD : ∫⁻ z in periodParallelotope τ M, f z < ⊤) {K : Set (Fin g → ℂ)} (hK : IsCompact K) :
    ∫⁻ z in K, f z < ⊤ := by
  let e := (LinearEquiv.ofBijective (periodLinearMap4 τ)
    ⟨period_linear_map_injective hτ, period_linear_map_surjective hτ⟩).toContinuousLinearEquiv
  have hK' : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  let N : ℤ := ⌈R / M⌉
  let S : Finset ((Fin g → ℤ) × (Fin g → ℤ)) :=
    Finset.Icc (fun _ => -N) (fun _ => N) ×ˢ Finset.Icc (fun _ => -N) (fun _ => N)
  let T : S → Set (Fin g → ℂ) := fun tileIdx =>
    (fun z => z - scaledLatticeVector τ M tileIdx.1.1 tileIdx.1.2) ⁻¹' periodParallelotope τ M
  have hcover : K ⊆ ⋃ tileIdx, T tileIdx := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := period_linear_map_surjective hτ z
    have hxy : ‖(x, y)‖ ≤ R := hR _ (by exact hz)
    have hx : ∀ j, |x j| ≤ R := fun j =>
      ((norm_le_pi_norm x j).trans (norm_fst_le (x, y))).trans hxy
    have hy : ∀ j, |y j| ≤ R := fun j =>
      ((norm_le_pi_norm y j).trans (norm_snd_le (x, y))).trans hxy
    refine Set.mem_iUnion.2 ⟨⟨(fun j => ⌊x j / M⌋, fun j => ⌊y j / M⌋), ?_⟩,
      sub_floor_lattice_mem_period_parallelotope τ hM x y⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨fun j => (floor_div_mem_Icc hM (hx j)).1, fun j => (floor_div_mem_Icc hM (hx j)).2⟩,
      ⟨fun j => (floor_div_mem_Icc hM (hy j)).1, fun j => (floor_div_mem_Icc hM (hy j)).2⟩⟩
  have hT : ∀ tileIdx, ∫⁻ z in T tileIdx, f z = ∫⁻ z in periodParallelotope τ M, f z := by
    intro tileIdx
    set v := scaledLatticeVector τ M tileIdx.1.1 tileIdx.1.2
    have hEmb := (MeasurableEquiv.subRight v).measurableEmbedding
    have hmp : MeasurePreserving (fun z => z - v) volume volume := measurePreserving_sub_right _ v
    calc ∫⁻ z in T tileIdx, f z = ∫⁻ z in T tileIdx, (fun w => f (w + v)) (z - v) := by
          simp only [sub_add_cancel]
      _ = ∫⁻ w in periodParallelotope τ M, f (w + v) :=
          hmp.setLIntegral_comp_preimage_emb hEmb (fun w => f (w + v)) (periodParallelotope τ M)
      _ = ∫⁻ w in periodParallelotope τ M, f w := lintegral_congr_ae (ae_restrict_of_ae (hper _ _))
  calc ∫⁻ z in K, f z ≤ ∫⁻ z in ⋃ tileIdx, T tileIdx, f z := lintegral_mono_set hcover
    _ ≤ ∑' tileIdx, ∫⁻ z in T tileIdx, f z := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun tileIdx _ => by rw [hT tileIdx]; exact hD

end ArithmeticCore.AbelianHeights2.ThetaQuasiPeriodicity
