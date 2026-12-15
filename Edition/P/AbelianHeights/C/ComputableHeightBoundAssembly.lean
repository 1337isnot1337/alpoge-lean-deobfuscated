/- Reading edition
Defines an explicit combined size function built from two given bound functions, proves it
computable, and uses it to assemble a computable height bound from the earlier coefficient
estimates.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.P.PrimitiveElementHeightEncoding

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AtlasAssembly

private lemma logHeight_map_eq_finrank_mul {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  let e := (Finite.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := ArithmeticCore.Roth2.Subspace2.mul_height_algebra_map2 (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

private lemma normalized_height_invariant {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] (x : F) :
    logHeight ![(1 : M), algebraMap F M x] / finrank ℚ M =
      logHeight ![(1 : F), x] / finrank ℚ F := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have h : ![(1 : M), algebraMap F M x] = fun i => algebraMap F M (![(1 : F), x] i) := by
    ext i; fin_cases i <;> simp
  have h1 : (0 : ℝ) < finrank F M := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [h, logHeight_map_eq_finrank_mul, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  field_simp

private lemma logHeight_pair_rat_eq (x : ℚ) : logHeight ![(1 : ℚ), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma le_of_div_le_linear {h C₀ J : ℝ} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (hIndexJ : 0 ≤ J)
    (h' : h / n ≤ C₀ * (J + 1)) : h ≤ d * max C₀ 0 * (J + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h'
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have h3 : 0 ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  nlinarith

private lemma power_basis_coeffs_unique {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ F) → ℚ}
    (h : ∑ k, (c k : F) * θ ^ (k : ℕ) = ∑ k, (c' k : F) * θ ^ (k : ℕ)) : c = c' := by
  have hIndexWeightEq : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ F) => θ ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast hIndexWeightEq.symm) (Fin.cast_injective _)
  funext k
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    rw [h, sub_self]) k
  exact sub_eq_zero.mp this

private lemma power_basis_coords_bounds {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ : ℝ}
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (α : F) (B : ℝ) (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := by
  obtain ⟨c, hc, hcb⟩ := hB α B hα
  obtain ⟨c', hc', hch⟩ := hH α
  have := power_basis_coeffs_unique hθ (hc.symm.trans hc')
  subst this
  exact ⟨c, hc, hcb, hch⟩

private lemma power_basis_coords_linear_bounds {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ CompatibleReduction T J : ℝ} (hIndexJ : 0 ≤ J)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (hHeightTheta : logHeight ![(1 : F), θ] ≤ T * (J + 1)) (α : F)
    (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp CompatibleReduction) (hHeightAlpha : logHeight ![(1 : F), α] ≤ T * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (CompatibleReduction + max C₂ 0)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  obtain ⟨c, hc, hcb, hch⟩ := power_basis_coords_bounds hθ hB hH α CompatibleReduction hα
  refine ⟨c, hc, fun k => (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0])),
    fun k => ?_⟩
  have h0 : 0 ≤ logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 := by
    linarith [logHeight_nonneg ![(1 : F), θ], logHeight_nonneg ![(1 : F), α]]
  have hm : 0 ≤ max C₃ 0 := le_max_right _ _
  calc logHeight ![(1 : ℚ), c k]
      ≤ C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := hch k
    _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm

private lemma minpoly_eq_monic_expansion {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    minpoly ℚ θ = Polynomial.X ^ finrank ℚ F + ∑ k : Fin (finrank ℚ F),
      Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ (k : ℕ) := by
  have hIndexWeightEq : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hMinpolyMonic : (minpoly ℚ θ).Monic := minpoly.monic (IsIntegral.of_finite ℚ θ)
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((minpoly ℚ θ).coeff i) * Polynomial.X ^ i),
    ← hIndexWeightEq]
  exact hMinpolyMonic.as_sum

private lemma minpoly_coeff_bounds {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ CompatibleReduction T J : ℝ} (hIndexJ : 0 ≤ J) (hT : 0 ≤ T)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hMinpolyHeight : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
      C₃ * (logHeight ![(1 : F), θ] + 1))
    (hHeightTheta : logHeight ![(1 : F), θ] ≤ T * (J + 1))
    (hα : ∀ φ : F →+* ℂ, ‖φ (θ ^ finrank ℚ F)‖ ≤ Real.exp CompatibleReduction) (k : Fin (finrank ℚ F)) :
    |((minpoly ℚ θ).coeff k : ℝ)| ≤ Real.exp (CompatibleReduction + max C₂ 0) ∧
      logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  have hsum : -(θ ^ finrank ℚ F) = ∑ k : Fin (finrank ℚ F),
      (((minpoly ℚ θ).coeff k : ℚ) : F) * θ ^ (k : ℕ) := by
    have h0 := minpoly.aeval ℚ θ
    rw [minpoly_eq_monic_expansion hθ] at h0
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      eq_ratCast] at h0
    linear_combination -h0
  obtain ⟨c, hc, hcb⟩ := hB _ CompatibleReduction (fun φ => by rw [map_neg, norm_neg]; exact hα φ)
  have hcc := power_basis_coeffs_unique hθ (hc.symm.trans hsum)
  have hk : (minpoly ℚ θ).coeff k = c k := (congr_fun hcc k).symm
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0]))
  · have h0 : 0 ≤ logHeight ![(1 : F), θ] + 1 := by linarith [logHeight_nonneg ![(1 : F), θ]]
    have hm : 0 ≤ max C₃ 0 := le_max_right _ _
    calc logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C₃ * (logHeight ![(1 : F), θ] + 1) := hMinpolyHeight k
      _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hT]) hm

private lemma minpoly_eq_of_int_ratios {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : ℤ) (N : Fin (finrank ℚ F) → ℤ)
    (hN : ∀ k : Fin (finrank ℚ F), ((N k : ℚ) / n) = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = monicPolynomialOfRatios (finrank ℚ F) n N := by
  rw [minpoly_eq_monic_expansion hθ, monicPolynomialOfRatios]
  simp only [hN]

private lemma norm_le_of_extension_bound {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {x : L} {B : ℝ}
    (h : ∀ φ : L' →+* ℂ, ‖φ (algebraMap L L' x)‖ ≤ B) (ψ : L →+* ℂ) : ‖ψ x‖ ≤ B := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have := h (NumberField.ComplexEmbedding.lift L' ψ)
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply] at this

private def weightedCoeffNorm2 {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v

private lemma weightedCoeffNorm_nonneg {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : 0 ≤ weightedCoeffNorm2 P E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos E).le _)

private lemma norm_map_aeval_le_of_norm_le_exp {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (φ : K →+* ℂ) (E : ℝ) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp E) :
    ‖φ (aeval x P)‖ ≤ weightedCoeffNorm2 P E := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, map_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _) (abs_nonneg _)

private lemma norm_pow_le_exp {F : Type} [Field F] {x : F} {φ : F →+* ℂ} {C₀ : ℝ} {n d : ℕ}
    (hn : n ≤ d) (hx : ‖φ x‖ ≤ Real.exp C₀) : ‖φ (x ^ n)‖ ≤ Real.exp (d * max C₀ 0) := by
  rw [map_pow, norm_pow]
  calc ‖φ x‖ ^ n ≤ Real.exp (max C₀ 0) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.exp_le_exp.mpr (le_max_left _ _))) n
    _ = Real.exp (n * max C₀ 0) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (d * max C₀ 0) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_max_right _ _))

private lemma card_assembly_index_le (𝒞 : Cone) {d₀ d' d : ℕ} (h₀ : d₀ ≤ d) (h' : d' ≤ d) :
    Fintype.card (CopyCoord 𝒞 d₀ d') ≤
      1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := by
  simp only [CopyCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h₀
  have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h'
  have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h'
  nlinarith

private lemma intCast_div_eq_of_eq_mul {K : Type} [Field K] [CharZero K] {z n : ℤ} {q : ℚ} (hn : n ≠ 0)
    (h : (z : ℚ) = q * n) : (z : K) / n = q := by
  have h' : (z : ℚ) / n = q := by
    rw [h]; field_simp
  have := congrArg (fun x : ℚ => (x : K)) h'
  simpa using this

private lemma power_expansion_of_ratios {K : Type} [Field K] {m : ℕ} {θ α : K} {n : ℤ} {N : Fin m → ℤ}
    {c : Fin m → ℚ} (h : α = ∑ k, (c k : K) * θ ^ (k : ℕ)) (hN : ∀ k, (N k : K) / n = c k) :
    hasPowerBasisExpansion θ n N α := by
  rw [hasPowerBasisExpansion, h]
  exact Finset.sum_congr rfl fun k _ => by rw [hN k]

private lemma finsupp_apply_le_sum3 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases hWitness : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hWitness
  · rw [Finsupp.notMem_support_iff.mp hWitness]
    exact Nat.zero_le _

private lemma card_support_le_pow_of_total_degree_le {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hIndexWeightEq : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  calc P.support.card = (P.support.image fun m : σ →₀ ℕ => (m : σ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        refine Fintype.mem_piFinset.mpr fun v => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (finsupp_apply_le_sum3 m v).trans ((le_totalDegree hm).trans hIndexWeightEq)
    _ = (N + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private lemma weightedCoeffNorm_le {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {E : ℝ}
    (hE : 0 ≤ E) {N : ℕ} (hIndexWeightEq : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) :
    weightedCoeffNorm2 P E ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ * (N * Real.exp E ^ N) := by
  have hTermBound : ∀ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v ≤
      N * Real.exp E ^ N := by
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum]
    have h1 : ∑ v ∈ m.support, m v ≤ N := (le_totalDegree hm).trans hIndexWeightEq
    have h2 : |(P.coeff m : ℝ)| ≤ N := by exact_mod_cast hc m
    exact mul_le_mul h2 (pow_le_pow_right₀ (Real.one_le_exp hE) h1) (by positivity)
      (Nat.cast_nonneg _)
  have hcard : (P.support.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast card_support_le_pow_of_total_degree_le P hIndexWeightEq
  calc weightedCoeffNorm2 P E ≤ ∑ _m ∈ P.support, (N * Real.exp E ^ N : ℝ) := Finset.sum_le_sum hTermBound
    _ = P.support.card * (N * Real.exp E ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma log_sum_coeff_bound_le (𝒞 : Cone) {N C₀ : ℕ} (h : 𝒞.HasComplexityAtMost N) (hC₀ : C₀ ≤ N) :
    Real.log (∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) + 1) ≤ N * (2 * N + 2) + N * N := by
  obtain ⟨_, _, _, _, _, _, hθ, hη, hΦ, _, _, _, hW, _⟩ := h
  have hMaxNonneg6 : 0 ≤ max (C₀ : ℝ) 0 := le_max_right _ _
  have hMaxLeN2 : max (C₀ : ℝ) 0 ≤ N := max_le (by exact_mod_cast hC₀) (Nat.cast_nonneg _)
  have hExpPowLe : Real.exp (max (C₀ : ℝ) 0) ^ N ≤ Real.exp (N * N) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMaxLeN2 (Nat.cast_nonneg _))
  have hσ : ((N + 1 : ℕ) : ℝ) ^ Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by simp) (by rw [Fintype.card_sum]; omega)
  have hP : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) := by positivity
  have hOneLeExp : (1 : ℝ) ≤ Real.exp (N * N) := Real.one_le_exp (by positivity)
  have hsum : ∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) ≤
      N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
    calc ∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0)
        ≤ ∑ _f : 𝒞.Φ, ((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N)) :=
          Finset.sum_le_sum fun f _ => (weightedCoeffNorm_le _ hMaxNonneg6 (hW f).1 (hW f).2).trans
            (mul_le_mul hσ (mul_le_mul_of_nonneg_left hExpPowLe (Nat.cast_nonneg _)) (by positivity)
              hP)
      _ = Fintype.card 𝒞.Φ * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ) (by positivity)
  have hNatPowBound : N * ((N + 1) ^ (2 * N) * N) + 1 ≤ (N + 1) ^ (2 * N + 2) := by
    have hQ : 1 ≤ (N + 1) ^ (2 * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_add]
    nlinarith
  have hRealPowBound : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1 ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) := by
    exact_mod_cast hNatPowBound
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp N := by
    push_cast
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hpos : 0 < ∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => weightedCoeffNorm_nonneg (𝒞.W f)
      (max (C₀ : ℝ) 0)]
  have hfin : ∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 ≤
      Real.exp (N * (2 * N + 2) + N * N) := by
    calc ∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) + 1
        ≤ (N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1) * Real.exp (N * N) := by nlinarith
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right hRealPowBound (Real.exp_pos _).le
      _ ≤ Real.exp N ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN1 _) (Real.exp_pos _).le
      _ = Real.exp (N * (2 * N + 2) + N * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
  calc Real.log (∑ f, weightedCoeffNorm2 (𝒞.W f) (max (C₀ : ℝ) 0) + 1)
      ≤ Real.log (Real.exp (N * (2 * N + 2) + N * N)) := Real.log_le_log hpos hfin
    _ = _ := Real.log_exp _

private def combinedSizeBound2 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

private lemma combinedSizeBound_computable {b h : ℕ → ℕ} (hb : Computable b)
    (hh : Computable h) : Computable (combinedSizeBound2 b h) := by
  have add : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have c : ∀ k : ℕ, Computable fun _ : ℕ => k := fun k => Computable.const k
  have i : Computable fun n : ℕ => n := Computable.id
  exact add (mul (add (c 1) (mul (add (c 4) (mul (c 3) i)) i))
      (mul hh (add (mul (c 2) (mul i i)) (c 1))))
    (add (add (add (mul i i) (add (mul i (add (mul (c 2) i) (c 2))) (mul i i))) i) hb)

theorem computable_bound_assembly : ChartPresentationFromInputs := by
  rintro ⟨hUniformization, hFBound, hBC⟩ ⟨hHomog, hCard, hCAux⟩
  refine ⟨combinedSizeBound2 hUniformization hHomog, combinedSizeBound_computable hFBound hCard, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize _ hDLe _ hStep
  have hC₂ := hBC N d C₀ hDLe hStep
  have hCBound := hCAux N d hDLe
  generalize hCTwoDef : (hUniformization N : ℝ) = C₂ at hC₂
  generalize hCThreeDef : (hHomog N : ℝ) = C₃ at hCBound
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (C₀ : ℝ) 0 := ⟨_, rfl⟩
  have hMaxNonneg6 : 0 ≤ E := hE ▸ le_max_right _ _
  have hC0LeE : C₀ ≤ E := hE ▸ le_max_left _ _
  obtain ⟨coeffNormSum, hCoeffSumDef⟩ : ∃ coeffNormSum : ℝ, coeffNormSum = ∑ f, weightedCoeffNorm2 (𝒞.W f) E := ⟨_, rfl⟩
  have hCoeffSumNonneg : 0 ≤ coeffNormSum := hCoeffSumDef ▸ Finset.sum_nonneg fun f _ => weightedCoeffNorm_nonneg _ _
  have hLogSumNonneg : 0 ≤ Real.log (coeffNormSum + 1) := Real.log_nonneg (by linarith)
  have hDENonneg : 0 ≤ (d : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) hMaxNonneg6
  obtain ⟨CompatibleReduction, hBDef⟩ : ∃ CompatibleReduction : ℝ, CompatibleReduction = d * E + Real.log (coeffNormSum + 1) + E := ⟨_, rfl⟩
  have hBNonneg : 0 ≤ CompatibleReduction := by rw [hBDef]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = d * E := ⟨_, rfl⟩
  have hTNonneg : 0 ≤ T := hT ▸ hDENonneg
  obtain ⟨Hc, hHcDef⟩ : ∃ Hc : ℝ, Hc = max C₃ 0 * (2 * T + 1) := ⟨_, rfl⟩
  have hHcNonneg : 0 ≤ Hc := hHcDef ▸ mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨Cb, hCbDef⟩ : ∃ Cb : ℝ, Cb = CompatibleReduction + max C₂ 0 := ⟨_, rfl⟩
  have hCbNonneg : 0 ≤ Cb := by rw [hCbDef]; linarith [le_max_right C₂ 0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      M = 1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := ⟨_, rfl⟩
  have hMaxLeN2 : E ≤ N := by rw [hE]; exact max_le (by exact_mod_cast hStep) (Nat.cast_nonneg _)
  have hDLeN : (d : ℝ) ≤ N := by exact_mod_cast hDLe
  have hDELe : (d : ℝ) * E ≤ N * N := mul_le_mul hDLeN hMaxLeN2 hMaxNonneg6 (Nat.cast_nonneg _)
  have hM' : (M : ℝ) ≤ ((1 + (4 + 3 * N) * N : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := hsize
    rw [hM]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul (by omega) hDLe) 1
  have hHcLe : Hc ≤ hHomog N * (2 * (N * N) + 1) := by
    rw [hHcDef, ← hCThreeDef, max_eq_left (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (Nat.cast_nonneg _)
  have hCbLe : Cb ≤ N * N + (N * (2 * N + 2) + N * N) + N + hUniformization N := by
    have hLogLe : Real.log (coeffNormSum + 1) ≤ N * (2 * N + 2) + N * N := by
      rw [hCoeffSumDef, hE]; exact log_sum_coeff_bound_le 𝒞 hsize hStep
    rw [hCbDef, hBDef, ← hCTwoDef, max_eq_left (Nat.cast_nonneg _)]
    linarith
  have key : (M : ℝ) * Hc + Cb ≤ combinedSizeBound2 hUniformization hHomog N := by
    have h := mul_le_mul hM' hHcLe hHcNonneg (Nat.cast_nonneg _)
    rw [combinedSizeBound2]
    push_cast at h ⊢
    linarith
  intro L L' _ _ _ _ _ t y D hGood hvalid hbdd hProdAux hProd hPoint hG hA
  obtain ⟨hd', -, -, -, -, -, -⟩ := hGood
  obtain ⟨hInt, hθ, -, hValidAux, -⟩ := hvalid
  obtain ⟨hBddFirst, hEvInvariant, hRootBound, sep, hMappedPoint, hLogDerivLe, hAckIterate⟩ := hbdd
  have hIndexJ : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hFinrankLe : finrank ℚ L ≤ d := le_trans (by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos) hd'
  have hB' := (hC₂ L' hd').1 D.scalar5 hInt hBddFirst hEvInvariant
  have hB := (hC₂ L hFinrankLe).1 D.primElt hθ hRootBound sep
  obtain ⟨hBL, hHReal⟩ := hCBound L' hd' D.scalar5 hInt
  obtain ⟨hMinpolyHeight, hH⟩ := hCBound L hFinrankLe D.primElt hθ
  have hL' : ∀ x : L', logHeight ![(1 : L'), x] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), x] ≤ T * (normalizedLogHeight3 t + 1) := fun x hx => by
    rw [hT, hE]; exact le_of_div_le_linear Module.finrank_pos hd' hIndexJ hx
  have hL : ∀ x : L, logHeight ![(1 : L), x] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), x] ≤ T * (normalizedLogHeight3 t + 1) := fun x hx => by
    rw [hT, hE]; exact le_of_div_le_linear Module.finrank_pos hFinrankLe hIndexJ hx
  have hExpC0Le : Real.exp C₀ ≤ Real.exp CompatibleReduction := Real.exp_le_exp.mpr (by rw [hBDef]; linarith)
  have hExpLe : Real.exp (d * max (C₀ : ℝ) 0) ≤ Real.exp CompatibleReduction :=
    Real.exp_le_exp.mpr (by rw [hBDef, ← hE]; linarith)
  have hGNormBound : ∀ φ : L' →+* ℂ, ‖φ D.G‖ ≤ Real.exp CompatibleReduction := by
    intro φ
    obtain ⟨f, hf⟩ := (hLogDerivLe φ).1
    have hW : ‖φ (aeval (D.trivialAbelianVariety t y) (𝒞.W f))‖ ≤ coeffNormSum + 1 := by
      have h1 := norm_map_aeval_le_of_norm_le_exp (𝒞.W f) (D.trivialAbelianVariety t y) φ E
        (fun v => ((hMappedPoint φ).2 v).trans (Real.exp_le_exp.mpr hC0LeE))
      have h2 : weightedCoeffNorm2 (𝒞.W f) E ≤ coeffNormSum := hCoeffSumDef ▸
        Finset.single_le_sum (fun f _ => weightedCoeffNorm_nonneg (𝒞.W f) E) (Finset.mem_univ f)
      linarith
    have hom : D.omega t y f * D.G = aeval (D.trivialAbelianVariety t y) (𝒞.W f) := div_mul_cancel₀ _ hValidAux
    have hGScaledBound : ‖φ D.G‖ * Real.exp (-C₀) ≤ coeffNormSum + 1 := by
      calc ‖φ D.G‖ * Real.exp (-C₀) ≤ ‖φ D.G‖ * ‖φ (D.omega t y f)‖ :=
            mul_le_mul_of_nonneg_left hf (norm_nonneg _)
        _ = ‖φ (aeval (D.trivialAbelianVariety t y) (𝒞.W f))‖ := by rw [← hom, map_mul, norm_mul, mul_comm]
        _ ≤ coeffNormSum + 1 := hW
    calc ‖φ D.G‖ = ‖φ D.G‖ * Real.exp (-C₀) * Real.exp C₀ := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (coeffNormSum + 1) * Real.exp C₀ := mul_le_mul_of_nonneg_right hGScaledBound (Real.exp_pos _).le
      _ = Real.exp (Real.log (coeffNormSum + 1) + C₀) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp CompatibleReduction := Real.exp_le_exp.mpr (by rw [hBDef]; linarith)
  have hm' := minpoly_coeff_bounds hInt hIndexJ hTNonneg hB' hBL (hL' _ hProdAux)
    (fun φ => (norm_pow_le_exp hd' (hBddFirst φ)).trans hExpLe)
  have hm := minpoly_coeff_bounds hθ hIndexJ hTNonneg hB hMinpolyHeight (hL _ hProd)
    (fun φ => (norm_pow_le_exp hFinrankLe (hRootBound φ)).trans hExpLe)
  obtain ⟨prim, hprim, hPrimCoord, hPrimHeight⟩ := power_basis_coords_linear_bounds hInt hIndexJ hB' hHReal (hL' _ hProdAux)
    (algebraMap L L' D.primElt) (fun φ => (hRootBound (φ.comp (algebraMap L L'))).trans hExpC0Le)
    (hL' _ (by rw [normalized_height_invariant]; exact hProd))
  have hCoordsT := fun a => power_basis_coords_linear_bounds hθ hIndexJ hB hH (hL _ hProd) (D.s * t a)
    (norm_le_of_extension_bound fun φ => ((hMappedPoint φ).2 (Sum.inl a)).trans hExpC0Le)
    (hL _ (by rw [← normalized_height_invariant (M := L')]; exact hPoint (Sum.inl a)))
  choose low hPowerEstimate3 hPermAux2 hCoeffVanish4 using hCoordsT
  have hCoordsSum := fun j => power_basis_coords_linear_bounds hInt hIndexJ hB' hHReal (hL' _ hProdAux) (D.trivialAbelianVariety t y (Sum.inr j))
    (fun φ => ((hMappedPoint φ).2 (Sum.inr j)).trans hExpC0Le) (hL' _ (hPoint (Sum.inr j)))
  choose high hDenJ hAbsJ hHeightJ using hCoordsSum
  obtain ⟨scale, hScaleEq, hScalePos, hScaleBound⟩ :=
    power_basis_coords_linear_bounds hInt hIndexJ hB' hHReal (hL' _ hProdAux) D.G hGNormBound (hL' _ hG)
  have hCoordsA := fun f => power_basis_coords_linear_bounds hInt hIndexJ hB' hHReal (hL' _ hProdAux) (D.A f)
    (fun φ => (hAckIterate φ f).trans hExpC0Le) (hL' _ (hA f))
  choose coeffScale hDenF hAbsF hHeightF using hCoordsA
  obtain ⟨r, hr⟩ : ∃ r : CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ, r =
      (Sum.elim (fun _ => (1 : ℚ)) (Sum.elim (fun k => (minpoly ℚ D.primElt).coeff k)
        (Sum.elim (fun k => (minpoly ℚ D.scalar5).coeff k) (Sum.elim prim
          (Sum.elim (fun p : 𝒞.θ × Fin (finrank ℚ L) => low p.1 p.2)
            (Sum.elim (fun p : 𝒞.η × Fin (finrank ℚ L') => high p.1 p.2)
            (Sum.elim scale fun p : 𝒞.Φ × Fin (finrank ℚ L') => coeffScale p.1 p.2)))))) :
        CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ) := ⟨_, rfl⟩
  have hRBound : ∀ l, |(r l : ℝ)| ≤ Real.exp Cb ∧ logHeight₁ (r l) ≤ Hc * (normalizedLogHeight3 t + 1) := by
    subst hCbDef hHcDef
    intro l
    rcases l with u | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩ <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] <;> rw [← logHeight_pair_rat_eq]
    · refine ⟨?_, ?_⟩
      · simpa using Real.one_le_exp (by linarith [le_max_right C₂ 0] : 0 ≤ CompatibleReduction + max C₂ 0)
      · rw [logHeight_pair_rat_eq, logHeight₁_one]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
    · exact hm k
    · exact hm' k
    · exact ⟨hPrimCoord k, hPrimHeight k⟩
    · exact ⟨hPermAux2 a k, hCoeffVanish4 a k⟩
    · exact ⟨hAbsJ j k, hHeightJ j k⟩
    · exact ⟨hScalePos k, hScaleBound k⟩
    · exact ⟨hAbsF f k, hHeightF f k⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ l, ((r l).den : ℤ) := ⟨_, rfl⟩
  have hNPos : 0 < n := hn ▸ Finset.prod_pos fun l _ => by exact_mod_cast (r l).den_pos
  have hint : ∀ l, ∃ z : ℤ, (z : ℚ) = r l * n := by
    intro l
    obtain ⟨m, hm⟩ : ((r l).den : ℤ) ∣ n := hn ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨(r l).num * m, ?_⟩
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ,
      ∀ l, (ζ (Sum.inl (true, l)) : ℚ) = r l * n := by
    choose z hz using hint
    exact ⟨Sum.elim (fun p => z p.2) 0, fun l => hz l⟩
  have hden : ζ (den true) = n := by
    have h := hζ (Sum.inl ())
    rw [hr] at h
    simp only [Sum.elim_inl, one_mul] at h
    exact_mod_cast h
  have hK : ∀ (K : Type) [Field K] [CharZero K] (l : CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')),
      (ζ (Sum.inl (true, l)) : K) / n = (r l : K) := fun K _ _ l => intCast_div_eq_of_eq_mul hNPos.ne' (hζ l)
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hden]; exact hNPos
  · rw [hden]
    exact minpoly_eq_of_int_ratios hInt n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]
    exact minpoly_eq_of_int_ratios hθ n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]; exact power_expansion_of_ratios hprim fun k => (hK L' _).trans (by simp [hr])
  · intro a; rw [hden]; exact power_expansion_of_ratios (hPowerEstimate3 a) fun k => (hK L _).trans (by simp [hr])
  · intro j; rw [hden]; exact power_expansion_of_ratios (hDenJ j) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden]; exact power_expansion_of_ratios hScaleEq fun k => (hK L' _).trans (by simp [hr])
  · intro f; rw [hden]; exact power_expansion_of_ratios (hDenF f) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden, hn]
    push_cast
    rw [Real.log_prod fun l _ => by exact_mod_cast (r l).den_pos.ne']
    have hcard : (Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast card_assembly_index_le 𝒞 hFinrankLe hd'
    have hHeightBoundNonneg : 0 ≤ Hc * (normalizedLogHeight3 t + 1) := mul_nonneg hHcNonneg (by linarith)
    calc ∑ l, Real.log ((r l).den : ℝ) ≤ ∑ _l : CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L'),
          Hc * (normalizedLogHeight3 t + 1) := Finset.sum_le_sum fun l _ => by
            refine le_trans ?_ (hRBound l).2
            rw [Rat.logHeight₁_eq_log_max]
            exact Real.log_le_log (by exact_mod_cast (r l).den_pos)
              (by exact_mod_cast le_max_right _ _)
      _ = Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) *
          (Hc * (normalizedLogHeight3 t + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M * (Hc * (normalizedLogHeight3 t + 1)) := mul_le_mul_of_nonneg_right hcard hHeightBoundNonneg
      _ ≤ (M * Hc + Cb) * (normalizedLogHeight3 t + 1) := by nlinarith
      _ ≤ combinedSizeBound2 hUniformization hHomog N * (normalizedLogHeight3 t + 1) :=
          mul_le_mul_of_nonneg_right key (by linarith)
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · have hc : c = true := hl
      subst hc
      have h1 : (ζ (Sum.inl (true, l)) : ℝ) = (r l : ℝ) * n := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hζ l)
        push_cast at this
        exact this
      have hnR : (0 : ℝ) < n := by exact_mod_cast hNPos
      have hMHcNonneg : 0 ≤ (M : ℝ) * Hc := mul_nonneg (Nat.cast_nonneg _) hHcNonneg
      rw [h1, hden, abs_mul, abs_of_pos hnR, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((hRBound l).1.trans (Real.exp_le_exp.mpr (by linarith))) hnR.le
    · exact (hl : False).elim

end ArithmeticCore.AbelianHeights2
