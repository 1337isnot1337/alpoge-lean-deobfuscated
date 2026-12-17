/- Reading edition
Represents infinite place matrices in real coordinates and scales them by place
weights. Assuming a dominating permutation, a successive minima family, nonzero
determinants, finite place integrality and a house bound, it bounds the normalized
product of successive minima using determinant and lattice covolume bounds. It also
proves each successive minimum is positive.
-/

import P.ExplicitBounds.L.LocalDeterminantsAndSuccessiveMinima
import P.ExplicitBounds.L.LatticeBoxCovolumeBound
import P.ExplicitBounds.C.CongruenceLatticeCovolume
import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def indexPlace : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

private def indexComponent : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm

private def recoverComplexCoordinate (w : InfinitePlace K) (k : Fin n) : (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)

private theorem recoverComplexCoordinate_embedding (w : InfinitePlace K) (k : Fin n) (z : Fin n → K) :
    recoverComplexCoordinate w k (mixedEmbeddingCoords K n z) = w.embedding (z k) := by
  unfold recoverComplexCoordinate
  split_ifs with hw
  · simp [mixedCoords_apply, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, mixedCoords_apply,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _

private def mixedMatrixMap (A : LocalFormMatrices K n) : (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => indexComponent p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k)) ∘ₗ
      recoverComplexCoordinate (indexPlace p.1) k

private theorem mixedMatrixMap_apply (A : LocalFormMatrices K n) (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    mixedMatrixMap A y p = indexComponent p.1 (∑ k, (indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k) *
      recoverComplexCoordinate (indexPlace p.1) k y) := by
  simp [mixedMatrixMap, LinearMap.sum_apply]

private theorem mixedMatrixMap_embedding (A : LocalFormMatrices K n) (z : Fin n → K) (p : index K × Fin n) :
    mixedMatrixMap A (mixedEmbeddingCoords K n z) p =
      indexComponent p.1 ((indexPlace p.1).embedding ((A.inf (indexPlace p.1) *ᵥ z) p.2)) := by
  rw [mixedMatrixMap_apply]
  congr 1
  simp only [recoverComplexCoordinate_embedding, Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem mixedMatrixMap_injective (A : LocalFormMatrices K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (mixedMatrixMap A) := by
  refine (injective_iff_map_eq_zero (mixedMatrixMap A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, recoverComplexCoordinate w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have hDetNeZero : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => recoverComplexCoordinate w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [mixedMatrixMap_apply] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [recoverComplexCoordinate, dif_pos hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [mixedMatrixMap_apply] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h0
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [recoverComplexCoordinate, dif_pos w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [recoverComplexCoordinate, dif_neg (not_isReal_iff_isComplex.2 w.2)] at h
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    simp at hRe hIm
    fin_cases i <;> simp_all

private theorem mixedMatrixMap_entry_bound (A : LocalFormMatrices K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (mixedMatrixMap A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, mixedMatrixMap_apply]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have hAbsLeNorm : ∀ (τ : index K) (c : ℂ), |indexComponent τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [indexComponent]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖recoverComplexCoordinate w k e‖ ≤ 2 := by
    intro w k
    unfold recoverComplexCoordinate
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (hAbsLeNorm _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k) * recoverComplexCoordinate (indexPlace p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem mixedMatrixMap_det_ne_zero (A : LocalFormMatrices K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (mixedMatrixMap A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (mixedMatrixMap A)).mulVec := by
    intro y y' h
    apply mixedMatrixMap_injective A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private theorem mixedMatrixMap_abs_det_le (A : LocalFormMatrices K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (mixedMatrixMap A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (mixedMatrixMap A)) (abv := AbsoluteValue.abs)
    (fun p q => mixedMatrixMap_entry_bound A hh p q)
  simpa [nsmul_eq_mul] using h

private theorem sum_index_eq_sum_mult (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (indexPlace τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, indexPlace, mult_isReal,
    mult_isComplex, two_mul]

private theorem card_index_eq_finrank : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]

private def scaledPlaceMatrix (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)

private theorem scaledPlaceMatrix_mulVec_norm (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [scaledPlaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]

private def successiveMinimaPermutation (hP : ExistsPermDominatingCoords) (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (w : InfinitePlace K) : Equiv.Perm (Fin n) :=
  Classical.choose (hP n (scaledPlaceMatrix A b w) fun i j => w.embedding (x i j))

private theorem no_nonzero_point_in_permuted_box (hP : ExistsPermDominatingCoords) (A : LocalFormMatrices K n) (a : FinitePlace K → Fin
    n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : IsSuccessiveMinimaFamily A a b x lam) (z : Fin n → K) (hz : z ∈ locallyAdmissibleVectors A a) (hZNeZero4 : z ≠ 0)
    (hBoxStrictBound : ∀ w i, Real.exp (-b w (successiveMinimaPermutation hP A b x w i)) *
      w ((A.inf w *ᵥ z) (successiveMinimaPermutation hP A b x w i)) < lam i / (n * 2 ^ n)) : False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hZNeZero4 (funext fun i => i.elim0)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let basisOfIndep : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑basisOfIndep = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := basisOfIndep.repr z with ht
  have hTNeZero : t ≠ 0 := fun h => hZNeZero4 (by
    have := basisOfIndep.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 hTNeZero
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have hTVanishAbove : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have hMemIff : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ spanFirstVectors x k ↔ ↑(basisOfIndep.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [spanFirstVectors, ← hbx, Module.Basis.mem_span_image]
  have hZNotMem : z ∉ spanFirstVectors x m.val := by
    rw [hMemIff]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ spanFirstVectors x i.val := by
      rw [hMemIff, ← hbx, basisOfIndep.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ weightedInfiniteNorm A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have hLamNonneg : 0 ≤ lam m := by rw [(hk m).2.1]; exact archimedean_gauge_nonneg _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have hZEqSum : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (basisOfIndep.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have hExpBound : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := successiveMinimaPermutation hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (scaledPlaceMatrix A b w) fun i j => w.embedding (x i j))
    set U := scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hZEqSum, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [hTVanishAbove i (Fin.lt_iff_val_lt_val.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, scaledPlaceMatrix_mulVec_norm]
      calc _ < lam i / (n * 2 ^ n) := hBoxStrictBound w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have hSumLtNR : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by rw [if_pos (by omega)]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have hJLt := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left hSumLtNR (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push_neg at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self hLamNonneg hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, scaledPlaceMatrix_mulVec_norm] at h
  have hBoundLtLam : weightedInfiniteNorm A b z < lam m := by
    unfold weightedInfiniteNorm
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, hJMax⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← hJMax]
    exact hExpBound w₀ j₀
  exact absurd ((hk m).2.2 z hz hZNotMem) (not_le.2 hBoundLtLam)

private def scaledMixedMatrix (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (indexPlace p.1) p.2)) * LinearMap.toMatrix' (mixedMatrixMap A)

private theorem scaledMixedMatrix_mulVec (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (scaledMixedMatrix A b *ᵥ y) p = Real.exp (-b (indexPlace p.1) p.2) * mixedMatrixMap A y p := by
  rw [scaledMixedMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]

private theorem scaledMixedMatrix_abs_det (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) :
    |(scaledMixedMatrix A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (mixedMatrixMap A)).det| := by
  rw [scaledMixedMatrix, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← sum_index_eq_sum_mult (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]

private theorem place_bound_of_mixed_box (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (ρ : index K × Fin n → ℝ) (hBoxStrictBound : ∀ p, |(scaledMixedMatrix A b *ᵥ mixedEmbeddingCoords K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, indexPlace τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := hBoxStrictBound (Sum.inl ⟨w, hw⟩, j)
    rw [scaledMixedMatrix_mulVec, mixedMatrixMap_embedding] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have hInl := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [indexPlace, indexComponent, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hBoxStrictBound (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := hBoxStrictBound (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [scaledMixedMatrix_mulVec, mixedMatrixMap_embedding] at h0 h1
    simp only [indexPlace, indexComponent, Complex.reLm_coe, Complex.imLm_coe] at h0 h1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have hInrZero := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have hInrOne := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith

theorem successive_minimum_pos (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : IsSuccessiveMinimaFamily A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) : 0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have hMulVecNeZero : A.inf w *ᵥ x i ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hMulVecNeZero
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (weighted_coord_le_weighted_infinite_norm A b (x i) w j)

theorem successive_minima_product_bound2 (hP : ExistsPermDominatingCoords) (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : IsSuccessiveMinimaFamily A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, placeNorm2 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, hLMem, hLSpec⟩ := exists_local_lattice_covolume_le A a hT
  have hLamBound := successive_minimum_pos A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := successiveMinimaPermutation hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have hC0Pos : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (indexPlace p.1)).symm p.2) / c0 with hρ
  have hRhoPos3 : ∀ p, 0 < ρ p := fun p => div_pos (hLamBound _) hC0Pos
  have hG : (scaledMixedMatrix A b).det ≠ 0 := by
    rw [scaledMixedMatrix, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (mixedMatrixMap_det_ne_zero A hA)
  have hApply := prod_le_det_mul_covolume L (scaledMixedMatrix A b) hG ρ hRhoPos3 (fun y hy hBoxStrictBound => by
    obtain ⟨z, hZMem, rfl⟩ := hLMem y hy
    by_contra hy0
    have hZNeZero4 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine no_nonzero_point_in_permuted_box hP A a b x lam hS z hZMem hZNeZero4 fun w i => ?_
    have h := place_bound_of_mixed_box A b z ρ hBoxStrictBound w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (indexPlace τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, card_index_eq_finrank]
  have hDetBound := mixedMatrixMap_abs_det_le A hh
  rw [Fintype.card_prod, card_index_eq_finrank, Fintype.card_fin] at hDetBound
  rw [hL, scaledMixedMatrix_abs_det] at hApply
  refine hApply.trans (mul_le_mul (mul_le_mul_of_nonneg_left hDetBound (Real.exp_pos _).le) hLSpec
    (ZLattice.covolume_pos L _).le (by positivity))

end ArithBounds.SubspaceTheorem2
