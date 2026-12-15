/- Reading edition
Proves idempotence of saturation on saturated graded families, shows submodule reduction
is sub-compatible with pullbacks and commutes with tensor products, and proves reduction
of saturated families preserves growth rate, monotonicity, and constants.
-/

module
public import P.ZeroEstimates.R.ReducedSaturatedFamilyDefinition
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
public import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

section ImportedGeneralCase
open Polynomial

theorem pointToModel_ne_zero5 {K : Type} [Field K] (s : OnePoint K) : point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [point2]
  | coe a => simp [point2]

theorem multMatrix_linear_eq_shiftMatrix {K : Type} [Field K] (α β : K) (n : ℕ) :
    multMatrix (C α * X + C β) n (n + 1) = shiftMatrix α β n := by
  ext i j
  simp only [multMatrix, shiftMatrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem IsSaturated2.comap_multMatrix_prod_linear {K : Type} [Field K] {N : FiniteRankModel.{0} K} {a : StructuralData N} (h : a.IsSaturated2) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).comap2 (multMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).comap2 (multMatrix (1 : K[X]) e e) = a e
    rw [Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
  | succ m ih =>
    intro l hl e
    have hNatDegreeLe : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (LinearProducts.is_linear_product_finset_prod (fun i : Fin m => l i.succ) fun i => hl _).natDegree_le2
      omega
    rw [Fin.prod_univ_succ, ← Truncation.mulMatrix_mul_mulMatrix _ hNatDegreeLe, ← SubmoduleModel.Sub.comap_comap2]
    show ((a (e + m + 1)).comap2 (multMatrix (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).comap2 _ = a e
    rw [multMatrix_linear_eq_shiftMatrix, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem IsSaturated2.saturation_eq_self2 {K : Type} [Field K] {N : FiniteRankModel.{0} K} {a : StructuralData N} (h : a.IsSaturated2) : a.saturation2 = a := by
  funext e
  refine le_antisymm ?_ (LinearProducts.le_saturation a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (IsSaturated2.comap_multMatrix_prod_linear h m l hl e).le


theorem dim_le_of_isShiftStable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {a : StructuralData N} (h : a.IsShiftStable) {ρ : ℝ}
    (hlg : ∀ e : ℕ, FiniteRankModel.size2 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := N) ((a e).map (evalRow p e)) ≤ ρ := by
  set L := FiniteRankModel.size2 (M := N) ((a e).map (evalRow p e))
  have step : ∀ j : ℕ, FiniteRankModel.size2 (a (e + j)) + L ≤ FiniteRankModel.size2 (a (e + j + 1)) := by
    intro j
    have h1 := LinearProducts.dim_eq_eval_add_comap_shift (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).comap2 (shiftMatrix p.2 (-p.1) (e + j)) :=
      SubmoduleModel.Sub.map_le_iff_le_comap2.1 (h _ _ _)
    have h3 : (a e).map (evalRow p e) ≤ (a (e + j + 1)).map (evalRow p (e + j + 1)) :=
      LinearProducts.monotone_eval_image h hp (by omega)
    have h4 := FiniteRankModel.dim_mono h2
    have h5 := FiniteRankModel.dim_mono h3
    linarith
  have ind : ∀ j : ℕ, j * L + FiniteRankModel.size2 (a e) ≤ FiniteRankModel.size2 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : FiniteRankModel.size2 (a (e + (j + 1))) = FiniteRankModel.size2 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := FiniteRankModel.dim_nonneg (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end ImportedGeneralCase


namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem red_bot {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteRankModel.dim_strictMono hlt
  rw [Z.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot] at h
  exact lt_irrefl _ h

theorem red_comap_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.comap2 (toF t)) ≤ (Z.red S).comap2 (t.map ι) :=
  SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((Z.red_shift_bounds t _).trans (Z.red.monotone (SubmoduleModel.Sub.map_le_iff_le_comap2.2 le_rfl)))

theorem red_sigmaTensor2 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (productSub U) = productSub fun j => Z.red (U j) := by
  classical
  have hle : Z.red (productSub U) ≤ productSub fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : algClosureZMod P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.red_comap_le t (U j)
    rw [ht, ht'] at this
    exact this
  refine Truncation.eq_of_le_of_dim_le2 hle (le_of_eq ?_)
  rw [Z.dim_red, rank_sigmaTensor, rank_sigmaTensor]
  exact Finset.sum_congr rfl fun j _ => Z.dim_red _

theorem reduced_saturated_family_spec {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    (Z.reducedSaturatedFamily 𝔟).HasFiniteDegree ∧ (Z.reducedSaturatedFamily 𝔟).growthRate = 𝔟.growthRate ∧ (Z.reducedSaturatedFamily 𝔟).degree4 ≤ 𝔟.degree4 ∧
      ∀ e, Z.reducedGradedFamily 𝔟 e ≤ (Z.reducedSaturatedFamily 𝔟).b e := by
  have h0 : FiniteRankModel.size2 (𝔟.b 0) = 0 := LinearProducts.dim_fin_zero _
  have hle : ∀ e : ℕ, FiniteRankModel.size2 (Z.reducedGradedFamily 𝔟 e) ≤ e * 𝔟.growthRate := by
    intro e
    have := 𝔟.monotone_growth_deficit (Nat.zero_le e)
    simp only [reducedGradedFamily, Z.dim_red]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have hHeightLe : ∀ s e, FiniteRankModel.size2 (M := R) ((Z.reducedGradedFamily 𝔟 e).map (evalRow (point2 s) e)) ≤ 𝔟.growthRate :=
    fun s e => dim_le_of_isShiftStable (Z.reduced_graded_family_shift_closed 𝔟) hle (pointToModel_ne_zero5 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.growthRate - 𝔟.degree4 ≤ FiniteRankModel.size2 (Z.reducedGradedFamily 𝔟 e) := by
    intro e
    simp only [reducedGradedFamily, Z.dim_red]
    have := le_ciSup h e
    unfold SaturatedFamily.degree4
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedFamily.gen_finiteDegree_of_linear_bounds (Z.reduced_graded_family_shift_closed 𝔟) 𝔟.growthRate 𝔟.degree4 hHeightLe hlg
  exact ⟨h1, h2, h3, h4⟩

theorem reduced_saturated_family_mono {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily4) : Z.reducedSaturatedFamily 𝔟 ≤ Z.reducedSaturatedFamily otherFamily4 := by
  rw [SaturatedFamily.le_iff_pointwise]
  intro e
  show (Z.reducedGradedFamily 𝔟).saturation2 e ≤ (Z.reducedGradedFamily otherFamily4).saturation2 e
  rw [LinearProducts.saturation_eq_iSup_comap, LinearProducts.saturation_eq_iSup_comap]
  refine iSup_mono fun x => ?_
  exact SubmoduleModel.Sub.comap_mono2 _ (Z.red.monotone (SaturatedFamily.le_iff_pointwise.1 h _))

theorem redFamily_const (S : M.Sub Unit) : Z.reducedSaturatedFamily (SaturatedFamily.const S) = SaturatedFamily.const (Z.red S) := by
  have hConstRed : Z.reducedGradedFamily (SaturatedFamily.const S) = (SaturatedFamily.const (Z.red S)).b := by
    funext e
    exact Z.red_sigmaTensor2 _
  apply SaturatedFamily.ext
  show (Z.reducedGradedFamily (SaturatedFamily.const S)).saturation2 = _
  rw [hConstRed]
  exact IsSaturated2.saturation_eq_self2 (SaturatedFamily.const (Z.red S)).sat

end ReductionData6

end ZeroEstimates.Field
