/- Reading edition
Combines compactness of reduced periods, lattice translations and theta continuity to
recover theta image points from limits with a nonvanishing complete characteristic
monomial.
-/

module
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma thetaSeries_level_lattice_shift {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : ThetaCharacteristic g M) :
    thetaSeries M τ (w + τ *ᵥ intVecToComplex2 ((M : ℤ) • m) + intVecToComplex2 ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (intVecToComplex2 ((M : ℤ) • m) ⬝ᵥ τ *ᵥ intVecToComplex2 ((M : ℤ) • m))) -
        2 * Real.pi * I * (intVecToComplex2 ((M : ℤ) • m) ⬝ᵥ w)) * thetaSeries M τ w c := by
  have hMNe : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := intVecToComplex2 ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := intVecToComplex2 ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold thetaSeries
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hb3
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have hWitness : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', intVecToComplex2]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [hb3]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [hb3]
  simp only [hWitness, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', hb3, intVecToComplex2, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def symmetricDirectionCoeff (D : Matrix (Fin g) (Fin g) ℂ) : SymmetricIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma continuous_symmetricCoordinate : Continuous (symmetricDirectionCoeff (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [symmetricDirectionCoeff, h, ite_true]
    fun_prop
  · simp only [symmetricDirectionCoeff, h, ite_false]
    fun_prop

private lemma sum_smul_symmetric_direction_eq {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, symmetricDirectionCoeff D p • symmetricDirection p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [symmetricDirectionCoeff, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symmetricDirectionCoeff]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [symmetricDirectionCoeff, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendsto_thetaSeries_of_symmetric (hS : PerturbedThetaSmoothness) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {w : Fin g → ℂ} (c : ThetaCharacteristic g M)
    {autShift : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (autShift k).IsSymm)
    (hSiegel5 : Tendsto autShift atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => thetaSeries M (autShift k) (ws k) c) atTop (𝓝 (thetaSeries M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
      thetaSeries M (perturbedPeriod τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => symmetricDirectionCoeff (autShift k - τ)) atTop (𝓝 0) := by
    have := ((continuous_symmetricCoordinate.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp hSiegel5
    have h0 : symmetricDirectionCoeff (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [symmetricDirectionCoeff]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have hInvShift : ∀ k, perturbedPeriod τ (symmetricDirectionCoeff (autShift k - τ)) = autShift k := fun k => by
    rw [perturbedPeriod, sum_smul_symmetric_direction_eq ((hsym k).sub hτ.1)]; abel
  have h0 : perturbedPeriod τ 0 = τ := by simp [perturbedPeriod]
  convert this using 2 with k
  · simp only [Function.comp_apply, hInvShift]
  · simp only [h0]


private lemma sourceSiegel_of_symmetric_reduced {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : isMinkowskiReduced c τ) : sourceSiegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma isCompact_reduced_trace_sublevel {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ isMinkowskiReduced c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have hClosedReduced : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | isMinkowskiReduced c τ} := by
      simp only [isMinkowskiReduced, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter hClosedReduced ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, hTraceEq12⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans hTraceEq12
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma exists_bounded_lattice_representative2 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ intVecToComplex2 ((M : ℤ) • m) - intVecToComplex2 ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have hYDetUnit : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have hYA : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ hYDetUnit, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have hWDecomp : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun hYA i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hMPos] at h1
    rw [div_lt_iff₀ hMPos] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ intVecToComplex2 ((M : ℤ) • fun j => ⌊a j / M⌋) -
      intVecToComplex2 ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := hWDecomp i
    simp only [Pi.sub_apply, mulVec, dotProduct, intVecToComplex2, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma limit_smul_mem_span_of_ne_zero {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (hWitness : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (hNonzero : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  have hTendsto : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp hWitness) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div hTendsto hi).congr' ?_
    filter_upwards [hTendsto.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul hWitness)⟩

private lemma siegel_action_one3 (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have hOneTopLeft : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have hBlockOneTwo : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have hBlockTwoOne : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have hOneBottomRight : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [symplecticAction2, symplecticNumerator, symplecticDenominator, hOneTopLeft, hBlockOneTwo, hBlockTwoOne, hOneBottomRight]
  simp

private lemma exists_symplectic_action_preimage (hReduction40 : symplecticActionWellDefined2)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ τ₀, sourceSiegel τ₀ ∧ symplecticAction2 γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨symplecticAction2 γ⁻¹ τ, (hReduction40 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (hReduction40 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    siegel_action_one3]

private lemma exists_even_level_theta_eq_level_two {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : ThetaCharacteristic g 2) :
    ∃ c : ThetaCharacteristic g M, thetaSeries M τ w c = thetaSeries 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [thetaSeries, key]

private lemma exists_subseq_constant_perm_phase {M : ℕ} (hM : 0 < M)
    (π : ℕ → ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ℕ → ThetaCharacteristic g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ rootFactor, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = rootFactor := by
  let S : Set ((ThetaCharacteristic g M ≃ ThetaCharacteristic g M) × (ThetaCharacteristic g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma mem_thetaPointImage_of_reduced_limit (hReduction40 : symplecticActionWellDefined2)
    (hAux44 : PerturbedThetaSmoothness) (hSmooth15 : levelTwoThetaNonvanishing) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c₀ τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (rootFactor : ThetaCharacteristic g M → ℂ)
    (hRootPow4 : ∀ c, rootFactor c ^ (8 * M ^ 2) = 1)
    (hCharSystem : ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
      isCompleteCharacteristicSystem M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (hScaledEq2 : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : ThetaCharacteristic g M),
          thetaSeries M (symplecticAction2 (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * rootFactor c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaSeries M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, sourceSiegel (τ k))
    (hAdmissible47 : ∀ k, isMinkowskiReduced c₀ (symplecticAction2 (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ}
    (hTendsto16 : Tendsto (fun k => Sum.elim (s k • thetaConstantVector M (τ k))
      (r k • fun c => thetaSeries M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (ThetaCharacteristic g M)} (hT : isCompleteCharacteristicSystem M T)
    (hEvalNeZero31 : eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) :
    x ∈ thetaPointImage g M := by
  set U := fun k => Sum.elim (s k • thetaConstantVector M (τ k))
    (r k • fun c => thetaSeries M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => hScaledEq2 k (τ k) (hτ k)
  set τ' := fun k => symplecticAction2 (γ k) (τ k) with hTauDef
  have hτ' : ∀ k, sourceSiegel (τ' k) := fun k => (hReduction40 g _ (hγ k) _ (hτ k)).2.1
  have hNeZero : ∀ c, rootFactor c ≠ 0 := fun c h => by
    have := hRootPow4 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hNormOne : ∀ c, ‖rootFactor c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (hRootPow4 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with hLamPos11
  set v : ℕ → ThetaCharacteristic g M → ℂ :=
    fun k c => (rootFactor c)⁻¹ * thetaSeries M (τ' k) 0 (π₀ c) with hWitness
  have hUInl : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaConstantVector, thetaConstant, hLamPos11, hWitness,
      hTauDef, h]
    field_simp [hσ k, hNeZero c]
  choose m q hApprox45 using fun k => exists_bounded_lattice_representative2 hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ intVecToComplex2 ((M : ℤ) • m k) -
    intVecToComplex2 ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (intVecToComplex2 ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ intVecToComplex2 ((M : ℤ) • m k))) -
      2 * Real.pi * I * (intVecToComplex2 ((M : ℤ) • m k) ⬝ᵥ w k)) with hmAux
  set v2 : ℕ → ThetaCharacteristic g M → ℂ :=
    fun k c => (rootFactor c)⁻¹ * thetaSeries M (τ' k) (w k) (π₀ c) with hVSpec3
  have hUInr : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := thetaSeries_level_lattice_shift hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ intVecToComplex2 ((M : ℤ) • m k) + intVecToComplex2 ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [hTauDef] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hmAux, hVSpec3]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : thetaSeries M (τ k) (z k) c = (σ k * rootFactor c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (intVecToComplex2 ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ intVecToComplex2 ((M : ℤ) • m k))) - 2 * Real.pi * I * (intVecToComplex2 ((M : ℤ) • m k) ⬝ᵥ
        w k)) * thetaSeries M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, hNeZero c, he]
    rw [hθ]
    field_simp [hσ k, hNeZero c, he]
  obtain ⟨normBound, hUNormBound⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U hTendsto16)
  have hLamNormBound : ∀ k, ‖lam k‖ ≤ normBound / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (hAdmissible47 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ normBound :=
      (norm_le_pi_norm (U k) _).trans (hUNormBound _ ⟨k, rfl⟩)
    rw [hUInl, hWitness] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, hNormOne, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hEvalInlEq : ∀ k, eval (fun c => U k (Sum.inl c)) (characteristicMonomial T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [characteristicMonomial, map_prod]
  have hEvalInlNormBound : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (characteristicMonomial T)‖ ≤
      (normBound / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (hAdmissible47 k)).2.2 _ (hCharSystem T hT)
    have he : eval (thetaConstantVector M (τ' k)) (characteristicMonomial (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, thetaSeries M (τ' k) 0 (π₀ c) := by
      simp [characteristicMonomial, map_prod, thetaConstantVector, thetaConstant, Finset.prod_map]
    rw [he] at hT'
    rw [hEvalInlEq, norm_prod]
    simp only [hUInl, hWitness, norm_mul, norm_inv, hNormOne, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hLamNormBound k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (hLamNormBound 0)) _)
  have hEvalInlTendsto : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (characteristicMonomial T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (characteristicMonomial T))) := by
    have hUInlTendsto : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp hTendsto16) (Sum.inl c)
    simp only [hEvalInlEq]
    rw [show eval (fun c => x (Sum.inl c)) (characteristicMonomial T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [characteristicMonomial, map_prod]]
    exact tendsto_finsetProd _ fun c _ => hUInlTendsto c
  set η := ‖eval (fun c => x (Sum.inl c)) (characteristicMonomial T)‖ / 2 with hη
  have hEtaPos : 0 < η := by positivity
  have hEvalNormEventuallyGt : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (characteristicMonomial T)‖ :=
    hEvalInlTendsto.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hEvalNeZero31)))
  set K := (normBound / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have hTraceEq12 : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [hEvalNormEventuallyGt] with k hk
    have h := hk.trans_le (hEvalInlNormBound k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log hEtaPos h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have hTauFrequentlyMem : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ isMinkowskiReduced c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (hTraceEq12.mono fun k hk => ⟨(hτ' k).1, hAdmissible47 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨autShift, ⟨hShiftMem, hShiftSpec, -⟩, φ₁, hφ₁, hTauPhiTendsto⟩ :=
    (isCompact_reduced_trace_sublevel hc₀ R).tendsto_subseq' hTauFrequentlyMem
  have hSiegel5 : sourceSiegel autShift := sourceSiegel_of_symmetric_reduced hc₀ hShiftMem hShiftSpec
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖autShift i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hTauPhiTendsto) i)) j).norm
  obtain ⟨ballRadius, hBetaUpperBound⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) ballRadius := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (hApprox45 (φ₁ k)).trans (hBetaUpperBound ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, hWSubseqTendsto⟩ := (isCompact_closedBall (0 : Fin g → ℂ) ballRadius).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have hPsiStrictMono : StrictMono ψ := hφ₁.comp hφ₂
  have hTauPsiTendsto : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 autShift) := hTauPhiTendsto.comp hφ₂.tendsto_atTop
  have hWPsiTendsto : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := hWSubseqTendsto
  have hUPsiTendsto : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := hTendsto16.comp hPsiStrictMono.tendsto_atTop
  have hVPsiTendsto : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (rootFactor c)⁻¹ * thetaSeries M autShift 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_thetaSeries_of_symmetric hAux44 hSiegel5 (π₀ c) (fun k => (hτ' _).1)
      hTauPsiTendsto tendsto_const_nhds).const_mul _
  have hVLimitNeZero : (fun c => (rootFactor c)⁻¹ * thetaSeries M autShift 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB autShift hSiegel5 hShiftSpec).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hNeZero,
      false_or] at h'
    rw [thetaConstant, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hUInl]
    exact (tendsto_pi_nhds.mp hUPsiTendsto) (Sum.inl c)
  obtain ⟨a, ha⟩ := limit_smul_mem_span_of_ne_zero hVPsiTendsto hx1 hVLimitNeZero
  have hVTwoPsiTendsto : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (rootFactor c)⁻¹ * thetaSeries M autShift ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_thetaSeries_of_symmetric hAux44 hSiegel5 (π₀ c) (fun k => (hτ' _).1)
      hTauPsiTendsto hWPsiTendsto).const_mul _
  have hVTwoLimitNeZero : (fun c => (rootFactor c)⁻¹ * thetaSeries M autShift ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := hSmooth15 g autShift hSiegel5 ws
    obtain ⟨c', hc'⟩ := exists_even_level_theta_eq_level_two hM h2 autShift ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hNeZero,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hUInr]
    exact (tendsto_pi_nhds.mp hUPsiTendsto) (Sum.inr c)
  obtain ⟨b, hb⟩ := limit_smul_mem_span_of_ne_zero hVTwoPsiTendsto hx2 hVTwoLimitNeZero
  obtain ⟨τ₀, hTauHalf, hTauZeroSpec⟩ := exists_symplectic_action_preimage hReduction40 (hγ 0) hSiegel5
  obtain ⟨σ₀, A₀, N₀, hSigmaZero, hA₀, hN₀⟩ := hScaledEq2 0 τ₀ hTauHalf
  rw [hTauZeroSpec] at hN₀
  have hInvMulVecCancel : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, hTauHalf, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaConstantVector, thetaConstant, hx, h]
    field_simp [hNeZero c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [hInvMulVecCancel] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [hNeZero c]

public theorem closure_recovery_reduction : ClosureRecoveryReduction := by
  intro hReduction40 hReduced hTRpow hAux44 hExistsT hSmooth15 g
  obtain ⟨c₀, hc₀, hClosedReduced⟩ := hReduced g
  obtain ⟨M₁, hM₁⟩ := hExistsT g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, hEvalNeZero31⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, hTendsto16⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ hAdmissible47 using fun k => hClosedReduced (τ k) (hτ k)
  choose π ζ hζ hCharSystem hScaledEq2 using fun k => hTRpow g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, rootFactor, hPhiSpec⟩ := exists_subseq_constant_perm_phase hM π ζ hζ
  rw [show u = _ from funext hu] at hTendsto16
  refine mem_thetaPointImage_of_reduced_limit hReduction40 hAux44 hSmooth15 hc₀ hM h2 hδ hB π₀ rootFactor
    (fun c => (hPhiSpec 0).2 ▸ hζ (φ 0) c) (fun T hT => (hPhiSpec 0).1 ▸ hCharSystem (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => hAdmissible47 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (hTendsto16.comp hφ.tendsto_atTop) hT hEvalNeZero31
  rw [← (hPhiSpec k).1, ← (hPhiSpec k).2]
  exact hScaledEq2 (φ k)

end ArithmeticCore.AbelianHeights2
