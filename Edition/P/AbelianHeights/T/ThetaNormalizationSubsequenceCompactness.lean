/- Reading edition
Reduces Siegel chart points by translating real parts modulo M², bounds imaginary
coordinates in a closed reduced region, and extracts convergent subsequences along which
all theta generator functions converge.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorNormalizationAlgebraicity
public import P.AbelianHeights.P.PolynomialGrowthOfThetaGenerators
public import P.AbelianHeights.T.ThetaTransformationDiscreteData
public import P.AbelianHeights.D.DerivedThetaFourierExpansions
import P.AbelianHeights.T.ThetaConstantDecayBounds
import P.AbelianHeights.N.NonvanishingThetaCharacteristics
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

open Filter Topology

private theorem aeval_apply_eq_eval2 {σ : Type} (v : σ → SiegelChartAlgebra g) (P : MvPolynomial σ ℂ) (x : siegelChartOpen g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change holomorphicAlgebra.value2 x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem prod_apply_chart {ι : Type} (s : Finset ι) (F : ι → SiegelChartAlgebra g) (x : siegelChartOpen g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (holomorphicAlgebra.value2 x) F s

private theorem theta_generator_has_fourier_expansion {M : ℕ} (hM : 0 < M) {F : SiegelChartAlgebra g}
    (hF : F ∈ thetaGeneratorAlgebra g M) : hasAdmissibleFourierExpansion ⊤ M F := by
  unfold thetaGeneratorAlgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (adjoin_has_fourier_expansion hM (minimal_algebra_le_generated g M hF)).mono le_top
  | algebraMap r => exact constant_has_fourier_expansion M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem hasAdmissibleFourierExpansion.eval_eq_of_periodic_shift {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : SiegelChartAlgebra g}
    (hF : hasAdmissibleFourierExpansion L M F) {x y : siegelChartOpen g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, homogeneousFourierTerm M (d i) (m i) y.1 = homogeneousFourierTerm M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [homogeneousFourierTerm, homogeneousFourierTerm, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem ThetaChartTransformation.exists_preimage_lift {M : ℕ} (Γ : ThetaChartTransformation g M) {F : SiegelChartAlgebra g}
    (hF : F ∈ thetaGeneratorAlgebra g M) : ∃ G ∈ thetaGeneratorAlgebra g M, Γ.comap7 G = F := by
  unfold thetaGeneratorAlgebra at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, hExistsG⟩ := exists_lift_finset_of_mem hF
    obtain ⟨G, hG, hGProp⟩ := hExistsG Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), hGProp⟩
  | algebraMap r => exact ⟨algebraMap ℂ (SiegelChartAlgebra g) r, Subalgebra.algebraMap_mem _ r, Γ.comap7.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem ThetaChartTransformation.lift_eq_of_discrete_data {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaChartTransformation g M}
    (h : Γ.discreteData2 = Γ'.discreteData2) {F : SiegelChartAlgebra g} (hF : F ∈ thetaGeneratorAlgebra g M) :
    Γ.comap7 F = Γ'.comap7 F := by
  have hle : thetaGeneratorAlgebra g M ≤ Γ.comap7.equalizer Γ'.comap7 :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.lift_eq_on_jacobianAlgebra_of_data hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_discriminant_twist_root (M : ℕ) : ‖thetaRootOfUnity M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [thetaRootOfUnity, h, norm_exp_ofReal_mul_I]

private theorem norm_thetaLevelEight_eq {M : ℕ} (Γ : ThetaChartTransformation g M) (x : siegelChartOpen g) (a : ThetaCharacteristic g M) :
    ‖(thetaGenerator M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖thetaConstant M (Γ.act (symmetricMatrixOfCoordinates x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : SiegelChartAlgebra g => H.1 x) (Γ.theta_constants_transform a)
  change (thetaGenerator M a).1 x = thetaRootOfUnity M ^ Γ.exponent a * (thetaGenerator M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, scaledThetaConstant_apply, norm_mul, norm_mul, norm_pow, norm_discriminant_twist_root, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖thetaConstant M (symmetricMatrixOfCoordinates (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.map_eq2 x]

private theorem imag_matrix_eq_of_imag_coords {x y : ExtendedSymmetricIndex g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (symmetricMatrixOfCoordinates y).map Complex.im = (symmetricMatrixOfCoordinates x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, symmetricMatrixOfCoordinates, symmetricMatrixOfCoords_apply]
  split_ifs <;> simp [h]

private theorem abs_im_coord_le_matrix (v : ExtendedSymmetricIndex g → ℂ) (p : SymmetricIndex g) :
    |(v (some p)).im| ≤ |(symmetricMatrixOfCoordinates v p.1.1 p.1.2).im| := by
  rw [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords_apply, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : SymmetricIndex g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem abs_im_coord_le_trace_div {c : ℝ} (hc : 0 < c) {v : ExtendedSymmetricIndex g → ℂ} (hWitness : IsReducedSiegel c (symmetricMatrixOfCoordinates v))
    (p : SymmetricIndex g) : |(v (some p)).im| ≤ imaginaryTrace2 (symmetricMatrixOfCoordinates v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(symmetricMatrixOfCoordinates v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (abs_im_coord_le_matrix v p) hc.le
    _ = c * |(symmetricMatrixOfCoordinates v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (symmetricMatrixOfCoordinates v p.1.1 p.1.1).im := hWitness.2.2.2 _ _
    _ ≤ imaginaryTrace2 (symmetricMatrixOfCoordinates v) := Finset.single_le_sum (f := fun j => (symmetricMatrixOfCoordinates v j j).im)
        (fun j _ => hc.le.trans (hWitness.2.2.1 j)) (Finset.mem_univ _)

private def reducedSiegelClosedSet (c : ℝ) : Set (ExtendedSymmetricIndex g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (symmetricMatrixOfCoordinates y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (symmetricMatrixOfCoordinates y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (symmetricMatrixOfCoordinates y).map Complex.im j j}

private theorem continuous_matrix_entry (i j : Fin g) :
    Continuous fun y : ExtendedSymmetricIndex g → ℂ => symmetricMatrixOfCoordinates y i j := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem isClosed_reducedSiegelSet (c : ℝ) : IsClosed (reducedSiegelClosedSet (g := g) c) := by
  simp only [reducedSiegelClosedSet, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (continuous_matrix_entry j j)).mul continuous_const)
  · have he : (fun y : ExtendedSymmetricIndex g → ℂ => v ⬝ᵥ (symmetricMatrixOfCoordinates y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => imQuadForm_symmetricMatrixOfCoords _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (continuous_matrix_entry j j)

private theorem siegel_of_mem_reduced {c : ℝ} (hc : 0 < c) {y : ExtendedSymmetricIndex g → ℂ} (hy : y ∈ reducedSiegelClosedSet c) :
    sourceSiegel (symmetricMatrixOfCoordinates y) := by
  refine (siegel_coords_iff_quadForm_pos _).2 fun v hWitness => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hWitness
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (symmetricMatrixOfCoordinates y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (symmetricMatrixOfCoordinates y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (imQuadForm_symmetricMatrixOfCoords _ v)

private def reduceRealParts (M : ℕ) (v : ExtendedSymmetricIndex g → ℂ) : ExtendedSymmetricIndex g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem reduceRealParts_im (M : ℕ) (v : ExtendedSymmetricIndex g → ℂ) (p : SymmetricIndex g) :
    (reduceRealParts M v (some p)).im = (v (some p)).im := by
  simp only [reduceRealParts, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem reduceRealParts_shift (M : ℕ) (v : ExtendedSymmetricIndex g → ℂ) (p : SymmetricIndex g) :
    ∃ n : ℤ, reduceRealParts M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [reduceRealParts, Option.elim_some]; push_cast; ring⟩

private theorem abs_re_reduceRealParts_le {M : ℕ} (hM : 0 < M) (v : ExtendedSymmetricIndex g → ℂ) (p : SymmetricIndex g) :
    |(reduceRealParts M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have hReduceRe : (reduceRealParts M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [reduceRealParts, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [hReduceRe, abs_le]
  constructor <;> nlinarith

private theorem reduceRealParts_mem_chart (M : ℕ) {v : ExtendedSymmetricIndex g → ℂ} (hWitness : v ∈ siegelChartOpen g) :
    reduceRealParts M v ∈ siegelChartOpen g := by
  have hv' : sourceSiegel (symmetricMatrixOfCoordinates v) := hWitness
  change sourceSiegel (symmetricMatrixOfCoordinates (reduceRealParts M v))
  exact ⟨symmetricMatrixOfCoords_isSymm _, by rw [imag_matrix_eq_of_imag_coords (reduceRealParts_im M v)]; exact hv'.2⟩

private theorem eventually_norm_ge_of_relation {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have hNormPos : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n hBound74 hOneLe12 hnBase
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (hOneLe12 j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (hBound74.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := hnBase.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem ThetaNormalization.exists_convergent_subseq_of_level {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ N : ThetaNormalization g M, ∃ δ₀ : MvPolynomial (ExtendedSymmetricIndex g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : ExtendedSymmetricIndex g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → siegelChartOpen g,
        Filter.Tendsto (fun k i => (N.normalizedGenerator i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : siegelChartOpen g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ thetaGeneratorAlgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.pos3
  have hMPos10 := hL.scaled_adjoint_product_nonneg
  have h4 := hL.four_dvd
  have hBaseCase : hasReducedChartRepresentative g M c := hL.reduction_of_genus_le le_rfl
  have hdom := exists_theta_norm_ge_half2 hMPos10 hL.theta_estimates
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have hc0Pos : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := ThetaNormalization.isAlgebraic_of_admissible_level hL
  obtain ⟨baseConst, c', hc', hDecay⟩ := thetaProduct_exponential_decay g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨σ₀, hSigmaSpec, hSigmaSpec11⟩ := exists_char_theta_const_ne_zero hMPos10 h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : SiegelChartAlgebra g, χ = ∏ s, thetaGenerator M (σ₀ s) := ⟨_, rfl⟩
  have hChiNeZero : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := exists_siegelChart_point ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = selectedThetaConstantProduct M (symmetricMatrixOfCoords t₀) σ₀ := by
      rw [hχ, prod_apply_chart, selectedThetaConstantProduct]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [scaledThetaConstant_apply, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact hSigmaSpec11 h1.symm
  have hChiMem : χ ∈ thetaGeneratorAlgebra g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (theta_constant_mem_jacobian_algebra M (σ₀ s))
  obtain ⟨q, hCoeffNeZero, hq⟩ := (halg N χ hChiMem).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hChiNeZero)
  have hP : ∀ j, ∃ P : MvPolynomial (ExtendedSymmetricIndex g) ℂ, MvPolynomial.aeval N.normalizedGenerator P = (q.coeff j : SiegelChartAlgebra g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.normalizedGenerator).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => hCoeffNeZero (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : holomorphicAlgebra.value2 (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.normalizedGenerator (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [aeval_apply_eq_eval2]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨boundConst, hUniformBound7⟩ := N.theta_norm_le_mul_normalization_norm
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max boundConst 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have hANonneg : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (thetaGenerator M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (hUniformBound7 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have hChiNormLe : ∀ y : siegelChartOpen g,
      ‖χ.1 y‖ ≤ ‖fun a => (thetaGenerator M a).1 y‖ ^ Fintype.card (ThetaCharacteristic g 2) := by
    intro y
    rw [hχ, prod_apply_chart, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (thetaGenerator M a).1 y) (σ₀ s)
  obtain ⟨L, hL, hEventually39⟩ := eventually_norm_ge_of_relation (e := fun n j => MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (hChiNormLe (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose frameSeq hGammaS using fun n => hBaseCase _ (x n).2
  have hSn : ∀ n, IsReducedSiegel c (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) := fun n => by
    rw [(frameSeq n).map_eq2 (x n)]
    exact hGammaS n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (ThetaCharacteristic g 2) * baseConst := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have hKeyImpl : ∀ n, ‖fun a => (thetaGenerator M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(frameSeq n).map (x n).1 none‖ ≤ A / c₀ ∧ imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) ≤ T₀ := by
    intro n hAn hEventually39
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(frameSeq n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ hc0Pos]
      have h1 := norm_thetaLevelEight_eq (frameSeq n) (x n) ((frameSeq n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (frameSeq n).map_eq2 (x n)] at h1
      calc ‖(frameSeq n).map (x n).1 none‖ * c₀ ≤
            ‖(frameSeq n).map (x n).1 none‖ * ‖thetaConstant M (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(thetaGenerator M ((frameSeq n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (thetaGenerator M a).1 (x n)‖ := norm_le_pi_norm (fun a => (thetaGenerator M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : ThetaCharacteristic g 2 → ThetaCharacteristic g M,
        σ' = fun s => (frameSeq n).perm (σ₀ ((frameSeq n).perm3.symm s)) := ⟨_, rfl⟩
    have hSigmaPrime2 : IsThetaResidueSelector σ' := fun s => by
      have h1 := (frameSeq n).preservesMembership _ _ (hSigmaSpec ((frameSeq n).perm3.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have hChiNormEq : ‖χ.1 (x n)‖ = ‖(frameSeq n).map (x n).1 none‖ ^ Fintype.card (ThetaCharacteristic g 2) *
        ‖selectedThetaConstantProduct M (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) σ'‖ := by
      rw [hχ, prod_apply_chart, norm_prod, selectedThetaConstantProduct, norm_prod, (frameSeq n).map_eq2 (x n), hσ']
      simp only [norm_thetaLevelEight_eq (frameSeq n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (frameSeq n).perm3.symm fun s =>
        ‖thetaConstant M ((frameSeq n).act (symmetricMatrixOfCoordinates (x n).1)) ((frameSeq n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := hEventually39
        _ = _ := hChiNormEq
        _ ≤ (A / c₀) ^ Fintype.card (ThetaCharacteristic g 2) *
              (baseConst * Real.exp (-c' * imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (hDecay M hMPos10 h4 _ (hSn n) σ' hSigmaPrime2) (norm_nonneg _)
              (pow_nonneg (div_nonneg hANonneg hc0Pos.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)))]
    have hLogBound : Real.log (L / K) ≤ -c' * imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)) * c' =
          -(-c' * imaginaryTrace2 (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg hLogBound
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ExtendedSymmetricIndex g → ℂ, ∀ n, y n = reduceRealParts M ((frameSeq n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have hyMem : ∀ n, y n ∈ siegelChartOpen g := fun n => by
    rw [hy n]
    exact reduceRealParts_mem_chart M ((frameSeq n).mapsTo (x n).2)
  obtain ⟨BadPrimesBound, hRadiusDef⟩ : ∃ BadPrimesBound : ℝ, BadPrimesBound = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have hADivNonneg : 0 ≤ A / c₀ := div_nonneg hANonneg hc0Pos.le
  have hT0DivNonneg : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (thetaGenerator M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 BadPrimesBound := by
    intro n hAn hEventually39
    obtain ⟨hκ, hT⟩ := hKeyImpl n hAn hEventually39
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [hRadiusDef]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖reduceRealParts M ((frameSeq n).map (x n).1) none‖ = ‖(frameSeq n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ BadPrimesBound := by
          rw [hRadiusDef, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖reduceRealParts M ((frameSeq n).map (x n).1) (some p)‖ ≤
            |(reduceRealParts M ((frameSeq n).map (x n).1) (some p)).re| +
              |(reduceRealParts M ((frameSeq n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (abs_re_reduceRealParts_le hMPos10 _ p) ?_
          rw [reduceRealParts_im]
          exact (abs_im_coord_le_trace_div hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ BadPrimesBound := by
          rw [hRadiusDef, add_assoc]
          exact le_add_of_nonneg_left hADivNonneg
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, hInfFiber⟩ := Finite.exists_infinite_fiber fun n => (frameSeq n).discreteData2
  have hinf : {n | (frameSeq n).discreteData2 = key}.Infinite := Set.infinite_coe_iff.1 hInfFiber
  obtain ⟨φ₁, hφ₁, hSubseqProp⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hKeyConst : ∀ k, (frameSeq (φ₁ k)).discreteData2 = (frameSeq (φ₁ 0)).discreteData2 := fun k => (hSubseqProp k).trans (hSubseqProp 0).symm
  have hyEventuallyBall : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 BadPrimesBound := (hθ.and hEventually39).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually hyEventuallyBall).frequently
  have hyS : ∀ n, y n ∈ reducedSiegelClosedSet c := by
    intro n
    have hS := hSn n
    have hImEq : (symmetricMatrixOfCoordinates (y n)).map Complex.im = (symmetricMatrixOfCoordinates ((frameSeq n).map (x n).1)).map Complex.im :=
      imag_matrix_eq_of_imag_coords fun p => by rw [hy n, reduceRealParts_im]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [hImEq]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ siegelChartOpen g := siegel_of_mem_reduced hc
    ((isClosed_reducedSiegelSet c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, hx0Maps⟩ := (frameSeq (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', hFPrimeMem, hF'⟩ := (frameSeq (φ₁ 0)).exists_preimage_lift hF
  have hFPrimeBound := theta_generator_has_fourier_expansion hMPos10 hFPrimeMem
  have hFSubseqEq : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), hyMem _⟩ := by
    intro k
    rw [← hF', ThetaChartTransformation.lift_eq_of_discrete_data hMPos10 (hKeyConst (ψ k)).symm hFPrimeMem]
    change F'.1 ⟨(frameSeq (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (frameSeq (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (hFPrimeBound.eval_eq_of_periodic_shift hMPos10.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact reduceRealParts_shift M _ p
  have hFBaseEq : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(frameSeq (φ₁ 0)).map x₀, (frameSeq (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext hx0Maps)
  rw [hFBaseEq]
  refine (tendsto_congr hFSubseqEq).2 ?_
  exact ((holomorphicAlgebra.continuous_coe2 F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), hyMem _⟩ : siegelChartOpen g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem ThetaNormalization.eventually_exists_generic_convergent_subseq (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : ThetaNormalization g M, ∃ δ₀ : MvPolynomial (ExtendedSymmetricIndex g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : ExtendedSymmetricIndex g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → siegelChartOpen g,
        Filter.Tendsto (fun k i => (N.normalizedGenerator i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : siegelChartOpen g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ thetaGeneratorAlgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, hcM0Spec⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 =>
    ThetaNormalization.exists_convergent_subseq_of_level (hcM0Spec M hM hMPos10 h4)⟩

end ArithmeticCore.AbelianHeights2
