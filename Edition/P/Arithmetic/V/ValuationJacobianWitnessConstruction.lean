/- Reading edition
Combines dual derivations, logarithmic derivative escape and algebraic size estimates to
construct bounded tuples satisfying the required Jacobian valuation inequality.
-/

module
public import P.Arithmetic.V.ValuationAdaptedLogJacobianTuples
public import P.Arithmetic.J.JacobianCoordinateSizeEstimates
public import P.Arithmetic.L.LogDerivativeMatrixTransformations
public import P.Arithmetic.A.AlgebraicLogDerivativeExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7.HeightTransfer2 DeriveValuationJacobianWitness

private theorem inv_mul_inv_pow_mul_pow_eq {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem derive_valuation_jacobian_witness : DeriveValuationJacobianWitness := by
  classical
  intro dual ext pole G G' hL hAdditionLaws hAlgOfSize alg model g P T s nb e t b hP hT he ht hb hBaseCoordNeZero hLogHeightDiv O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set iterBound := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ iterBound := fun i hi => iterate_mono_of_le4 hG g hi
  have hGGLe : G (G iterBound) ≤ G' g := (iterate_mono_of_le4 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
  have hgA : iterBound ≤ G iterBound := (hG.lowerTail _).le
  obtain ⟨hn, hM⟩ := pairBounded_n_le_and_M_lt hP
  have hng : g ≤ iterBound := lv 0 (by norm_num)
  set E₀ := coordinateSizeData P T hP.2.1
  have hCardLe : Fintype.card E₀.τ ≤ G (G iterBound) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.lowerTail _).le))
  obtain ⟨hRegular, -⟩ := hAlgOfSize E₀ (G (G iterBound)) hCardLe
  have hAlgXInv : ∀ c, AlgOfSize2 iterBound (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize2 iterBound (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (alg_of_size_coord_and_inv hAdditionLaws hP c).1 (lv 1 (by norm_num)),
      EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (alg_of_size_coord_and_inv hAdditionLaws hP c).2 (lv 2 (by norm_num))⟩
  have hMemSet : ∀ c, P.x (T c) ∈ {a : P.K | AlgOfSize2 (G (G iterBound)) (P.x ∘ T) a} := fun c =>
    EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hAlgXInv c).1 (hgA.trans (hG.lowerTail _).le)
  have hJacNe : P.logJacobian2 (P.x ∘ T) ≠ 0 := by
    rw [log_jacobian_coords_eq_prod_inv hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, huMem, hu0, huSpec⟩ := exists_valuation_adapted_tuple P O hRegular hMemSet hJacNe
  obtain ⟨i₀, hi₀⟩ := hBaseCoordNeZero
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have hbNeZero : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (huMem l) hGGLe, hu0, ?_⟩
  have hProdNeZero : b i * P.logJacobian2 u ^ e ≠ 0 := mul_ne_zero hbNeZero (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ hProdNeZero, O.valuation_le_one_iff]
  obtain ⟨O', hOEq⟩ := EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_extension_valuationSubring O
  rw [← hOEq]
  have hGauss := EffectiveDerivationBounds.HasBoundedGaussianWitness.transcendenceBasis_algClosure hP
  let E : IndependentParameterField := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, hGauss.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, hOEq]
    exact hO.1 q
  choose D hD using fun l => EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_derivation_extension_algClosure
    (EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u l)
  have hLogDerivMem : ∀ l z, AlgOfSize2 (G iterBound) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    log_deriv_mem_algebraic_closure alg hGauss O O' hOEq hO.1 (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => huSpec l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, hXiSize, hRData, hIndepAux, hMemR, hEigenMemR⟩ :=
    model E O' iterBound hQ' hGauss (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have hCardEq : Fintype.card ι = Fintype.card (Fin P.n) := card_eq_of_isTranscendenceBasis hξ hGauss
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq hCardEq).symm
  obtain ⟨F, hFSpec, hFAux⟩ := exists_dual_log_deriv_expansion dual ext ξ hξ
  have hFIntegral : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), AlgOfSize2 iterBound E.y z → IsIntegral R (F j z / z) := fun j =>
    hEigenMemR (F j) fun k => ⟨if j = k then 1 else 0, by rw [hFSpec]; split_ifs <;> simp⟩
  have hIntegralR : ∀ (a : P.K) (m : ℕ), m ≤ iterBound → AlgOfSize2 m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => hMemR _ trivial
      ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 (EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 ha hm)) hmem
  let derivFin : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let xiFin : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have hDerivDecomp : ∀ l z, D l z = ∑ k, D l (xiFin k) / xiFin k * derivFin k z := fun l z => by
    rw [hFAux (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := logDerivMatrix (K := AlgebraicClosure P.K) D xiFin with hX
  have hDetMem : X.det ∈ O' := det_mem_valuationSubring O' X fun k l => by
    simpa [hX, logDerivMatrix] using hLogDerivMem l (xiFin k) (hXiSize (eqv k))
  set jacDet := (logDerivMatrix derivFin (P.x ∘ T)).det with hDetNe6
  have hJacIntegral : IsIntegral R jacDet := isIntegral_det R _ fun c j =>
    (hFIntegral (eqv j)).2 _ trivial ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 (hAlgXInv c).1)
  have hrel : α (P.logJacobian2 (P.x ∘ T) / P.logJacobian2 u) = jacDet * X.det := by
    rw [← det_dual_log_deriv_eq_jacobian_ratio u hu0 D hD, log_deriv_matrix_change_of_basis derivFin D xiFin hDerivDecomp, Matrix.det_mul]
  set ρ := α (b i * P.logJacobian2 (P.x ∘ T) ^ e)⁻¹ * jacDet ^ e with hρ
  have hRhoMem : ρ ∈ O' := by
    set scaledJac := b i * P.logJacobian2 (P.x ∘ T) ^ e with hkPowLeTwoH
    have hProdNeZero2 : scaledJac ≠ 0 := mul_ne_zero hbNeZero (pow_ne_zero _ hJacNe)
    have hDetMemO : jacDet ∈ O' := EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hJacIntegral
    by_cases hψ : scaledJac⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((hOEq _).2 hψ) (O'.pow_mem hDetMemO e)
    have hHeightMemO : scaledJac ∈ O := by
      simpa using (O.mem_or_inv_mem scaledJac⁻¹).resolve_left hψ
    have hAlgSize : AlgOfSize2 iterBound (P.x ∘ T) scaledJac := by
      have h := alg_of_size_mul_inv_coord_prod_pow hG hAdditionLaws hP he (hb i)
      rw [← log_jacobian_coords_eq_prod_inv hT] at h
      exact EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 h (lv 3 (by norm_num))
    have hScaledMemR : α scaledJac ∈ R := hIntegralR scaledJac iterBound le_rfl hAlgSize ((hOEq _).2 hHeightMemO)
    have hScaledAlgE : AlgOfSize2 iterBound E.y (α scaledJac) :=
      (EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 hAlgSize
    by_cases hint : IsIntegral R ρ
    · exact EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hint
    exfalso
    have hAlphaMul : α scaledJac * ρ = jacDet ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hProdNeZero2, map_one, one_mul]
    have hAlgebraic : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      is_algebraic_of_basis_or_inv_mem hGauss R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (hIntegralR _ iterBound le_rfl (hAlgXInv c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (hIntegralR _ iterBound le_rfl (hAlgXInv c).2 h)
    obtain ⟨O₁, hPoleMem, hPoleLe, hPoleAux, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α scaledJac) ρ (transcendence_basis_of_pair_bounded hP) (fg_top_intermediateField P) inferInstance hAlgebraic hRData
      (fun j => (hFIntegral j).1) hScaledMemR ((map_ne_zero _).2 hProdNeZero2) (fun j => (hFIntegral j).2 _ trivial hScaledAlgE)
      (hAlphaMul ▸ hJacIntegral.pow e) hint
    have hcont : ContainsCoords (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact hPoleLe _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact hPoleLe _ (hIntegralR _ g hng (ht j) ((hOEq _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := hLogHeightDiv _ hPoleMem hcont
    set a' := b i' * P.logJacobian2 u' ^ e with ha'
    have haNeZero : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have hAlphaInvMem : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ haNeZero, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have hRatioMem : α (b i' / b i) ∈ O₁ := by
      refine hPoleLe _ (hIntegralR _ (G (G g)) (lv 2 (by norm_num)) (algOfSize_div2 hG hAdditionLaws E₀ (hb i') (hb i))
        ((hOEq _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have hDetMemPole : (logDerivMatrix derivFin u').det ∈ O₁ := det_mem_valuationSubring O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have hAlphaJacEq : α (P.logJacobian2 (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [log_jacobian_coords_eq_prod_inv hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have hAlphaBNeZero : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul haNeZero)
    have hAlphaJacPowNe : α (P.logJacobian2 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul haNeZero)
    have key : ρ = α (b i' / b i) * (logDerivMatrix derivFin u').det ^ e * α a'⁻¹ := by
      rw [det_log_deriv_matrix_factorization ext hP hT derivFin u', ← hDetNe6, hρ, hkPowLeTwoH, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at hAlphaJacEq ⊢
      rw [hAlphaJacEq]
      exact inv_mul_inv_pow_mul_pow_eq _ _ _ _ _ e hAlphaBNeZero hAlphaJacPowNe
    exact hPoleAux (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ hRatioMem (O₁.pow_mem hDetMemPole e)) hAlphaInvMem)
  have hAlphaJacUNe : α (P.logJacobian2 u) ≠ 0 := (map_ne_zero _).2 hu0
  have hAlphaJacNe : α (P.logJacobian2 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 hJacNe
  have h₁ : (α (P.logJacobian2 u))⁻¹ = jacDet * X.det / α (P.logJacobian2 (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.logJacobian2 u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ hRhoMem (O'.pow_mem hDetMem e)

end ArithmeticCore.Complete2.IdealSheafHeightBounds
