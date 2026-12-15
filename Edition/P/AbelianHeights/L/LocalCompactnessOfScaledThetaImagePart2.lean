/- Reading edition
Combines reduction theory, compactness of bounded reduced regions, level-subgroup coset
representatives, and theta transformation laws to prove local compactness of scaled
theta-value images.
-/

module

public import P.AbelianHeights.S.ScaledThetaTopologyHypotheses
public import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBoundsPart2
public import P.AbelianHeights.T.ThetaLatticeTranslation
public import P.AbelianHeights.T.ThetaSymplecticTransformationAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private lemma finite_coset_reps_level_subgroup {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, IsCongruentToIdentity L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with hClosedReduced
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have hRedPick : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have hRedMulSubOneZero : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hRedPick, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun hRedMulSubOneZero i) j
    simp only [hClosedReduced, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma sourceSiegel_of_imBound {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : isMinkowskiReduced c τ) : sourceSiegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma isCompact_reduced_bounded_siegel {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ isMinkowskiReduced c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have hEntryContinuous : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hMatrixSetClosed : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ isMinkowskiReduced c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [isMinkowskiReduced, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (hEntryContinuous i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (hEntryContinuous i j)).abs)
        ((Complex.continuous_im.comp (hEntryContinuous i i)).min (Complex.continuous_im.comp (hEntryContinuous j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (hEntryContinuous i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (hEntryContinuous i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (hEntryContinuous i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset hMatrixSetClosed ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, hImTraceLeB⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (hImTraceLeB.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have hAbsImEntryLe : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) hAbsImEntryLe)


private lemma symplecticAction_continuousOn {g : ℕ} (hA : symplecticActionWellDefined2)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (symplecticAction2 γ) {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} := by
  intro τ hτ
  have hDetIsUnit : IsUnit (symplecticDenominator γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (symplecticNumerator γ) := by
    unfold symplecticNumerator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (symplecticDenominator γ) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (symplecticDenominator γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (symplecticDenominator γ τ).det := by
      have := NormedRing.inverse_continuousAt hDetIsUnit.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (symplecticAction2 γ) τ := by
    unfold symplecticAction2
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma exists_pos_lower_bound_norm_on_compact {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (hNonzero : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, hNormMin⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (hNonzero x₀ hx₀), fun x hx => hNormMin hx⟩

private lemma eval_monomialProd {g M : ℕ} (x : ThetaCharacteristic g M → ℂ)
    (T : Finset (ThetaCharacteristic g M)) : eval x (characteristicMonomial T) = ∏ c ∈ T, x c := by
  simp [characteristicMonomial]

private lemma bounded_height_near_nonvanishing {g M : ℕ} (hA : symplecticActionWellDefined2)
    (hFinite34 : thetaFunctionTransformationLaw) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (hLower32 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : ThetaCharacteristic g M → ℂ} {T : Finset (ThetaCharacteristic g M)}
    (hT : isCompleteCharacteristicSystem M T) (hWitness : eval v (characteristicMonomial T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), sourceSiegel τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → isMinkowskiReduced c (symplecticAction2 γ τ') →
      s • thetaConstantVector M τ' ∈ O → ∑ i, ((symplecticAction2 γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [eval_monomialProd] at hWitness
  have hNormProdPos : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 hWitness
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with hEtaDef
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [hEtaDef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ hClosedReduced hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have hThetaNormProdLower : η * ‖thetaConstantVector M τ'‖ ^ n < ∏ c ∈ T, ‖thetaConstantVector M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖thetaConstantVector M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖thetaConstantVector M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖thetaConstantVector M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖thetaConstantVector M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, hThetaTransform2, hTransformCondition⟩ := hFinite34 g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := hTransformCondition τ' hτ'
    have hTransform17 : ∀ c, thetaConstantVector M (symplecticAction2 γ τ') (π c) =
        s₀ * ζ c * thetaConstantVector M τ' c := by
      intro c
      have := hθ 0 c
      simpa [thetaConstantVector, thetaConstant, mulVec_zero] using this
    have hZetaNormOne : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖thetaConstantVector M (symplecticAction2 γ τ') (π c)‖ =
        ‖s₀‖ * ‖thetaConstantVector M τ' c‖ := by
      intro c; rw [hTransform17, norm_mul, norm_mul, hZetaNormOne, mul_one]
    have hImageSiegel := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, hDecompBound⟩ := hLower32 _ hImageSiegel hClosedReduced
    have hχ' := hDecompBound _ (hThetaTransform2 T hT)
    rw [eval_monomialProd, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have hDeltaLeNormMul : δ ≤ ‖s₀‖ * ‖thetaConstantVector M τ'‖ := by
      have h1 : ‖thetaConstant M (symplecticAction2 γ τ') c'‖ =
          ‖s₀‖ * ‖thetaConstantVector M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have hDeltaPowLeNormMulPow : δ ^ n ≤ (‖s₀‖ * ‖thetaConstantVector M τ'‖) ^ n := pow_le_pow_left₀ hδ.le hDeltaLeNormMul n
    have hNormScalePowPos : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((symplecticAction2 γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖thetaConstantVector M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hDeltaPowLeNormMulPow hη.le
        _ = ‖s₀‖ ^ n * (η * ‖thetaConstantVector M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖thetaConstantVector M τ' c‖ := mul_lt_mul_of_pos_left hThetaNormProdLower hNormScalePowPos
        _ ≤ _ := hχ'
    have hCPos : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((symplecticAction2 γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((symplecticAction2 γ τ') i i).im)) := by
      rw [div_lt_iff₀ hCPos]; linarith
    have hLogQLt := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def refineCharacteristic {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : ThetaCharacteristic g M) :
    ThetaCharacteristic g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma theta_refineCharacteristic {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    thetaSeries (M * K) τ z (refineCharacteristic K hK c) = thetaSeries M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [thetaSeries, refineCharacteristic, key]

private lemma refineCharacteristic_congr {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : ThetaCharacteristic g M) :
    ThetaCharacteristicCongruent (M * K) M (refineCharacteristic K hK c) (refineCharacteristic K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [refineCharacteristic]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma level_transform_theta_vector_proportional {g M : ℕ}
    (hAnalytic35 : CongruenceThetaTransformation) (hA : symplecticActionWellDefined2)
    (hNonvanish11 : EvenLevelThetaNonvanishing) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, IsCongruentToIdentity L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          thetaVector M (symplecticAction2 δ τ) (A *ᵥ z) =
            μ • thetaVector M τ z := by
  have hTwoLeM : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := hAnalytic35 g M hTwoLeM
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, hEpsilonProperty, hEpsilonTransform⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := hEpsilonTransform τ hτ
  let c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have hThetaTransform : thetaVector M (symplecticAction2 δ τ) (A *ᵥ z) =
      (h z * ε (refineCharacteristic K hK c₀)) • thetaVector M τ z := by
    funext c
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
    rw [← theta_refineCharacteristic hK, ← theta_refineCharacteristic hK τ z c,
      hEpsilonProperty (refineCharacteristic K hK c₀) (refineCharacteristic K hK c)
        (refineCharacteristic_congr hM hK c₀ c)]
    exact hθ z (refineCharacteristic K hK c)
  refine ⟨h z * ε (refineCharacteristic K hK c₀), fun h0 => ?_, hThetaTransform⟩
  apply hNonvanish11 g M (symplecticAction2 δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [hThetaTransform, h0, zero_smul]

private lemma exists_real_coords {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with hDiagEq4
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with hA6
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [hA6, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [hDiagEq4, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma reduce_to_fundamental_box {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ thetaVector M τ z =
        μ • thetaVector M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := exists_real_coords hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hCastMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hMod5 : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + periodVector2 τ P Q := by
    rw [hz]
    funext i
    simp only [hw, periodVector2, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => hMod5 _, fun j => hMod5 _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [hzw, theta_translation_formula g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma scalar_norm_le_of_vector_bound {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (hWitness : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma thetaConst_part_norm_le {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • thetaConstantVector M τ‖ ≤ ‖scaledThetaConstantsAndValues M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (scaledThetaConstantsAndValues M τ z s r) (Sum.inl c)

private lemma thetaValue_part_norm_le {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • thetaVector M τ z‖ ≤ ‖scaledThetaConstantsAndValues M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (scaledThetaConstantsAndValues M τ z s r) (Sum.inr c)

theorem scaledTheta_locally_compact (hCont12 : scaledThetaContinuousOn)
    (hAnalytic35 : CongruenceThetaTransformation) (hNonvanish11 : EvenLevelThetaNonvanishing) :
    scaledThetaLocallyCompact := by
  have hA : symplecticActionWellDefined2 := symplectic_action_well_defined
  have hDerivedProperty : siegelReductionExists := reduction_theory_of_inputs symplectic_action_well_defined
    minkowski_reduction_exists max_imDet_attained siegel_reduction_constant_exists
  intro g
  obtain ⟨c, hc, hClosedReduced⟩ := hDerivedProperty g
  obtain ⟨M₁, hM₁⟩ := thetaConstant_bounds_reduced g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hLevelDvdM τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hLevelDvdM
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hBaseLevelLeM : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hLevelDvdM
    omega
  obtain ⟨C, δ, hδ, hLower32⟩ := hM₁ M hBaseLevelLeM
  obtain ⟨T, hT, hχ⟩ := exists_nonvanishing_theta_subset g M hM h4 τ hτ
  obtain ⟨B, O₁, hNeighborhood, hB⟩ :=
    bounded_height_near_nonvanishing hA theta_symplectic_transformation h2 hM hδ hLower32 hT hχ
  obtain ⟨L, hL, hLevelProperty⟩ := level_transform_theta_vector_proportional (g := g) hAnalytic35 hA hNonvanish11 hM h2
  obtain ⟨R, hRSymplectic, hExistsCongruentRep⟩ := finite_coset_reps_level_subgroup (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ isMinkowskiReduced c σ ∧
    ∑ i, (σ i i).im ≤ B} with hSZeroDef
  have hBaseSetCompact : IsCompact S₀ := isCompact_reduced_bounded_siegel hc B
  have hBaseSetSiegel : ∀ σ ∈ S₀, sourceSiegel σ := fun σ hσ => sourceSiegel_of_imBound hc hσ.1 hσ.2.1
  set translatedUnion := ⋃ ρ ∈ R, symplecticAction2 ρ '' S₀ with hUnionDef
  have hTranslatedUnionCompact : IsCompact translatedUnion := R.isCompact_biUnion fun ρ hρ =>
    hBaseSetCompact.image_of_continuousOn ((symplecticAction_continuousOn hA (hRSymplectic ρ hρ)).mono hBaseSetSiegel)
  have hTranslatedUnionSiegel : ∀ σ ∈ translatedUnion, sourceSiegel σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, hSigmaMemBase, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (hRSymplectic ρ hρ) σ₀ (hBaseSetSiegel σ₀ hSigmaMemBase)).2.1
  set parameterSet : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (translatedUnion ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with hBoxDef2
  have hParameterSetCompact : IsCompact parameterSet := by
    refine (hTranslatedUnionCompact.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hParameterSetSiegel : parameterSet ⊆ {p | sourceSiegel p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact hTranslatedUnionSiegel _ hq
  have hMapContinuousOn : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      scaledThetaConstantsAndValues M p.1 p.2 1 1) {p | sourceSiegel p.1} :=
    (hCont12 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      thetaConstantVector M p.1) parameterSet :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (hMapContinuousOn.mono hParameterSetSiegel)).congr fun p _ => by funext c; simp [scaledThetaConstantsAndValues]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      thetaVector M p.1 p.2) parameterSet :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (hMapContinuousOn.mono hParameterSetSiegel)).congr fun p _ => by funext c; simp [scaledThetaConstantsAndValues, thetaVector]
  obtain ⟨m₁, hm₁, hFirstUniformBound⟩ := exists_pos_lower_bound_norm_on_compact hParameterSetCompact hF₁ fun p hp =>
    hNonvanish11 g M p.1 0 hM h2 (hParameterSetSiegel hp)
  obtain ⟨m₂, hm₂, hSecondUniformBound⟩ := exists_pos_lower_bound_norm_on_compact hParameterSetCompact hF₂ fun p hp =>
    hNonvanish11 g M p.1 p.2 hM h2 (hParameterSetSiegel hp)
  set p₀ := thetaConstantsAndValues M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (parameterSet ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (hParameterSetCompact.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact hParameterSetSiegel hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      hNeighborhood
  · intro τ' z s r hτ' hx
    have h1 : s • thetaConstantVector M τ' ∈ O₁ := hx.1
    have hxn : ‖scaledThetaConstantsAndValues M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, hGammaSymplectic, hReduced2⟩ := hClosedReduced τ' hτ'
    have hImageTraceBound := hB τ' s γ₀ hτ' hGammaSymplectic hReduced2 h1
    have hImageMemBase : symplecticAction2 γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ hGammaSymplectic τ' hτ').2.1.1, hReduced2, hImageTraceBound⟩
    obtain ⟨ρ, hRhoMem, hcong⟩ := hExistsCongruentRep γ₀ hGammaSymplectic
    have hRhoGammaSymplectic : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (hRSymplectic ρ hRhoMem) hGammaSymplectic
    have hact : symplecticAction2 (ρ * γ₀) τ' = symplecticAction2 ρ (symplecticAction2 γ₀ τ') :=
      (hA g γ₀ hGammaSymplectic τ' hτ').2.2 ρ (hRSymplectic ρ hRhoMem)
    have hImageMemTranslatedUnion : symplecticAction2 (ρ * γ₀) τ' ∈ translatedUnion := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, hRhoMem, _, hImageMemBase, rfl⟩
    obtain ⟨A, hATransform⟩ := hLevelProperty (ρ * γ₀) hRhoGammaSymplectic hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, hTransform17⟩ := hATransform 0
    obtain ⟨μ₁, hμ₁, hMuRelation⟩ := hATransform z
    rw [mulVec_zero] at hTransform17
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, hMod5⟩ := reduce_to_fundamental_box hM (hTranslatedUnionSiegel _ hImageMemTranslatedUnion) (A *ᵥ z)
    set τ'' := symplecticAction2 (ρ * γ₀) τ' with hTauAux17
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ parameterSet := ⟨(τ'', a, b), ⟨hImageMemTranslatedUnion, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : scaledThetaConstantsAndValues M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = scaledThetaConstantsAndValues M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun hTransform17 c
        simp only [thetaVector, Pi.smul_apply, smul_eq_mul] at e
        simp only [scaledThetaConstantsAndValues, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaConstantVector,
          thetaConstant, e]
        field_simp
      · have e := congrFun hMuRelation c
        have e' := congrFun hMod5 c
        simp only [thetaVector, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [scaledThetaConstantsAndValues, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine scalar_norm_le_of_vector_bound hm₁ (hFirstUniformBound _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact thetaConst_part_norm_le τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine scalar_norm_le_of_vector_bound hm₂ (hSecondUniformBound _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact thetaValue_part_norm_le τ'' w _ _

end ArithmeticCore.AbelianHeights2
