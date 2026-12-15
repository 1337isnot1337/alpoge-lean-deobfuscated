/- Reading edition
Shows jet intersection dimensions of a saturated family depend only on the first chart row
up to scaling, using triangular truncated symmetric power matrices, and decompose under
Frobenius pullback.
-/

module
public import P.Auxiliary.J.JetIntersectionDimensionRecursion

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

section ExcessPairs
variable {u : Matrix (Fin 2) (Fin 2) K}

private def truncMatrix (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (linearForm u 0 ^ (j : ℕ) * linearForm u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_linearForm_pow_mul (hu : u 0 1 = 0) (i j n : ℕ) : (linearForm u 0 ^ j * linearForm u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (linearForm u 1 ^ n).coeff (i - j) else 0 := by
  rw [show linearForm u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [linearForm, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem trunc_mul_symPow (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symPowMatrix u e = truncMatrix u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [symPowMatrix, truncMatrix]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [symPowMatrix, coeff_linearForm_pow_mul hu, ite_eq_right_iff]
    omega

private theorem truncChange_det_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (truncMatrix u q e).det ≠ 0 := by
  obtain ⟨hTopLeftNeZero, hBottomRightNeZero⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [truncMatrix, coeff_linearForm_pow_mul hu, coeff_zero_eq_eval_zero]
    simp [linearForm, hTopLeftNeZero, hBottomRightNeZero]
  · intro i j hij
    simp only [truncMatrix, coeff_linearForm_pow_mul hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem map_truncChange_le_sigmaTensor (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (productSub fun i : Fin q => X i).map (truncMatrix u q e) ≤ productSub fun i : Fin q => X i := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [mem_sigmaTensor_iff] at hx ⊢
  intro i
  simp only [arithmeticAction_apply, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [truncMatrix, coeff_linearForm_pow_mul hu, hk]
    exact Submodule.zero_mem _

private theorem chartValue_mul_triangular_le (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.jetIntersectionDim (u * g) q X ≤ 𝔟.jetIntersectionDim g q X := by
  classical
  have hDetMulNeZero : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := productSub fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).comap2 (symPowMatrix (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.monotone_jet_truncated_images hDetMulNeZero q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have hFamilyBound : ∀ e, FiniteRankModel.size2 (F e) ≤ 𝔟.jetIntersectionDim g q X := fun e => by
    refine (FiniteRankModel.dim_strictMono.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← FiniteRankModel.dim_map_of_comap_bot (SubmoduleModel.Sub.comap_bot_of_leftInverse (Matrix.nonsing_inv_mul _ (truncChange_det_ne_zero hu hd q (e + q)).isUnit))]
    refine FiniteRankModel.dim_strictMono.monotone ((SubmoduleModel.Sub.map_inf_le2 _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (map_truncChange_le_sigmaTensor hu q _ hX))
    simp only [A, SubmoduleModel.Sub.map_map2, symPowMatrix_mul, ← SubmoduleModel.Sub.comap_comap2]
    rw [← trunc_mul_symPow hu (Nat.le_add_left q e), ← SubmoduleModel.Sub.map_map2]
    exact (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_comap_le2 _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := FiniteRankModel.exists_limit_of_monotone F hF ⟨_, Set.forall_mem_range.2 hFamilyBound⟩
  rw [SaturatedFamily.jetIntersectionDim, inf_comm]
  erw [CompleteValuedLattice.inf_iSup_directed hA.directed_le D]
  exact (FiniteRankModel.dim_strictMono.monotone (iSup_le hb)).trans (le_of_tendsto' hlim hFamilyBound)

private theorem chartValue_le_of_row_smul (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetIntersectionDim g' q X ≤ 𝔟.jetIntersectionDim g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using chartValue_mul_triangular_le 𝔟 hg hu (by simp [hg, hg']) q hX

theorem SaturatedFamily.chartValue_eq_of_row_smul (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetIntersectionDim g' q X = 𝔟.jetIntersectionDim g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (chartValue_le_of_row_smul 𝔟 hg hg' h q hX) (chartValue_le_of_row_smul 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end ExcessPairs

theorem hom_app_sigmaTensor {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (productSub A) = productSub (M := N) fun j => φ.app Unit (A j) := by
  simp only [productSub, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Hom.app_finset_inf]
  congr 1; funext j; exact φ.comapComm _ _

theorem SaturatedFamily.chartValue_map_of_preservesDim (𝔟 : SaturatedFamily M) {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).jetIntersectionDim g q (fun i => φ.app Unit (X i)) = 𝔟.jetIntersectionDim g q X := by
  simp only [SaturatedFamily.jetIntersectionDim, SaturatedFamily.jets_hom 𝔟 φ hφ, ← hom_app_sigmaTensor φ fun i : Fin q => X i, ← SubmoduleModel.Hom.app_inf]
  exact dim_app_eq φ hφ _ _

private theorem mul_add_residue_lt {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem mem_pull_mul_iff {p m : ℕ} (a : StructuralData M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, mul_add_residue_lt j r⟩) ∈ (a m).1 := by
  simp only [StructuralData.pull, FiniteRankModel.mem_iInf_of_finite, SubmoduleModel.Sub.mem_comap2]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : act2 M.W (representativeOrZero K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, mul_add_residue_lt j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [arithmeticAction_apply, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, mul_add_residue_lt _ r⟩]
    · simp [representativeOrZero]
    · intro i _ hi
      simp only [representativeOrZero, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem SaturatedFamily.chartValue_pull_eq_sum (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).jetIntersectionDim (chartMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.jetIntersectionDim (chartMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.jets (chartMatrix (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : SubmoduleModel.Sub.comap2 (selectionMatrix K e.symm) (StructuralData.pull q J (q * m) ⊓ productSub fun i : Fin (q * m) => X i) =
      SubmoduleModel.Sub.stack fun r : Fin q => J m ⊓ productSub fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_pi2, mem_pull_mul_iff, mem_sigmaTensor_iff,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [SaturatedFamily.jetIntersectionDim, SaturatedFamily.jets_pull_chart]
  rw [← FiniteRankModel.dim_comap_selection_matrix e.symm, hS, FiniteRankModel.dim_prod]

end LocalModels
end AuxiliaryTheory
