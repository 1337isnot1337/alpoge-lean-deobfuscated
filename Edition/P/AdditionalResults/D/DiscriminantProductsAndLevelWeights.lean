/- Reading edition
Establishes transformation laws for level weights and discriminant products, constructs
equivariant cyclotomic Fourier expansions, and relates the products to exponential
logarithmic tails.
-/

module

public import P.AdditionalResults.U.UniformFourierCoefficientGrowth
public import P.AdditionalResults.P.ProjectiveLineDiscriminantTwists
public import P.Consequences.D.DiscriminantRatioModularInvariancePart2
public import P.Consequences.C.CyclotomicEulerProductsAndTwistedDiscriminantsPart2

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

theorem chartRatio_eq_discriminant_div (l : ProjectiveLine3 p) (τ : ℍ) : lineDiscRatio l τ = discriminantAtLine l τ / ModularForm.discriminant τ := by
  cases l <;> simp [lineDiscRatio, discriminantTwist, cuspMatrix, discriminantAtLine]

theorem levelFactor_lineChartMatrix (l : ProjectiveLine3 p) : levelFactor (cuspMatrix l) = lineLevel l := by
  cases l <;> simp [levelFactor, cuspMatrix, lineLevel]

theorem chartRatio_ne_zero (l : ProjectiveLine3 p) (τ : ℍ) : lineDiscRatio l τ ≠ 0 :=
  chartRatio_eq_discriminant_div l τ ▸ div_ne_zero (discriminantAtLine_ne_zero l τ) (ModularForm.discriminant_ne_zero τ)

theorem mdiff_chartRatio (l : ProjectiveLine3 p) : MDiff (lineDiscRatio l) := by
  rw [funext (chartRatio_eq_discriminant_div l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (mdiff_discriminantAtLine l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem chartProduct_ne_zero (n : Option (ZMod p) → ℕ) (τ : ℍ) : discriminantRatioProduct n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (chartRatio_ne_zero l τ)

theorem mdiff_chartProduct (n : Option (ZMod p) → ℕ) : MDiff (discriminantRatioProduct n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (mdiff_chartRatio l)).pow _

theorem chartProduct_add (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : discriminantRatioProduct (n + n') τ = discriminantRatioProduct n τ * discriminantRatioProduct n' τ := by
  simp [discriminantRatioProduct, pow_add, Finset.prod_mul_distrib]

theorem chartOrder_add (n n' : Option (ZMod p) → ℕ) : discriminantProductOrder (n + n') = discriminantProductOrder n + discriminantProductOrder n' := by
  simp [discriminantProductOrder, add_mul, Finset.sum_add_distrib]

theorem scaled_chartProduct_eq_prod (n : ProjectiveLine3 p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * discriminantRatioProduct n τ = ∏ l, discriminantRatio l τ ^ n l := by
  simp only [discriminantRatioProduct, Fintype.prod_option, discriminantRatio, chartRatio_eq_discriminant_div, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem det_reduce_sl2_ne_zero (g : SL(2, ℤ)) : (reduceMod p g.1).det ≠ 0 := by simp [H.det_reduce]

theorem scaled_chartProduct_smul (g : SL(2, ℤ)) {n n' : ProjectiveLine3 p → ℕ} (h : ∀ l, n' (actOnLine (reduceMod p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * discriminantRatioProduct n' (g • τ) = (p : ℂ) ^ (12 * n none) * discriminantRatioProduct n τ := by
  rw [scaled_chartProduct_eq_prod, scaled_chartProduct_eq_prod, ← (actOnLine_bijective (det_reduce_sl2_ne_zero g)).prod_comp]
  simp only [h, discriminantRatio_SL2_invariant]

theorem levelWeight_none (k : Fin 2) (u : Fin 2 → ZMod p) :
    cuspRankOne k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold cuspRankOne
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cuspMatrix, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem levelWeight_some (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    cuspRankOne k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold cuspRankOne
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cuspMatrix, adjugate_fin_two, vecMulVec_apply]

theorem det_levelWeight (k : Fin 2) (l : ProjectiveLine3 p) (u : Fin 2 → ZMod p) : (cuspRankOne k l u).det = 0 := by
  cases l <;> simp only [levelWeight_none, levelWeight_some] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem levelWeight_ne_zero (k : Fin 2) (l : ProjectiveLine3 p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : cuspRankOne k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [levelWeight_none, levelWeight_some] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem levelWeight_smul (k : Fin 2) (l : ProjectiveLine3 p) (a : ZMod p) (u : Fin 2 → ZMod p) : cuspRankOne k l (a • u) = a • cuspRankOne k l u := by
  cases l <;> simp only [levelWeight_none, levelWeight_some] <;> split_ifs <;> simp [mul_assoc]

theorem adjugate_levelWeight_zero (l : ProjectiveLine3 p) (u : Fin 2 → ZMod p) : (cuspRankOne 0 l u).adjugate = cuspRankOne 1 l u := rfl
theorem adjugate_levelWeight_one (l : ProjectiveLine3 p) (u : Fin 2 → ZMod p) : (cuspRankOne 1 l u).adjugate = cuspRankOne 0 l u := LevelSubspace.adjugate_adjugate2 _

theorem weight_smul2 (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : ModMatrix p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : OrthogonalToSubspace U (a • X) ↔ OrthogonalToSubspace U X :=
    ⟨H.isOrthoToGenerators_of_smul ha, fun h => H.isOrthoToGenerators_of_smul (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem wt_modularAction (i y : ℕ) (U : Sub p) {g h : ModMatrix p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : ModMatrix p) (m : ℝ) :
    wt i y (conjugateSubspace g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.mul_mul_mem_modularAction_iff hg hh) rfl rfl) (if_congr (H.isOrthoToGenerators_action_iff hg hh) rfl rfl)

theorem IsAdmissibleData.smul5 (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) {X : ModMatrix p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ)
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (weight_smul2 _ _ ψ ha X 0))

theorem IsAdmissibleData.constantLift_eq_coeff (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (k : Fin 2) (l : ProjectiveLine3 p) :
    (cuspOrder k c ψ l : ℤ) = c ψ 0 (cuspRankOne k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (det_levelWeight _ _ _) (levelWeight_ne_zero _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg3 _ _ _ _ _)

theorem IsAdmissibleData.constantLift_eq_scaled_weight (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (k : Fin 2) (l : ProjectiveLine3 p) :
    (cuspOrder k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (cuspRankOne k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (det_levelWeight _ _ _) (levelWeight_ne_zero _ _ (by simp)), ← H.constantLift_eq_coeff hψ, Int.cast_natCast]

theorem errorSubspace_modularAction_iff (U : Sub p) {g h : ModMatrix p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : ModMatrix p) :
    LevelSubspace.IsOrthoOrMem (conjugateSubspace g h U) (g * X * h) ↔ LevelSubspace.IsOrthoOrMem U X := by
  have e : Module.finrank (ZMod p) (conjugateSubspace g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.mul_inv_mul_inv_cancel hg hh A⟩)
      U).finrank_eq.symm
  simp only [LevelSubspace.IsOrthoOrMem, H.mul_mul_mem_modularAction_iff hg hh, H.isOrthoToGenerators_action_iff hg hh, e]

theorem ext_eq_of_levelWeight_transport {k : Fin 2} {l l' : ProjectiveLine3 p} {g h A : ModMatrix p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * cuspRankOne k l u * h = cuspRankOne k l' (A *ᵥ u)) (ψ : LevelSubspace p) : ext k (conjugateSubspace g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (errorSubspace_modularAction_iff ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (errorSubspace_modularAction_iff ψ hg hh _).1 (by rwa [e, r])⟩

theorem IsAdmissibleData.constantLift_eq_of_weight_transport (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) {k : Fin 2} {l l' : ProjectiveLine3 p} {g h A : ModMatrix p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * cuspRankOne k l u * h = cuspRankOne k l' (A *ᵥ u)) : cuspOrder k c (conjugateSubspace g h ψ) l' = cuspOrder k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.constantLift_eq_scaled_weight (ψ := conjugateSubspace g h ψ) (LargeGaloisImages.H.schemeClass_modularAction hg hh hψ), H.constantLift_eq_scaled_weight hψ]
  exact congrArg _ ((weight_smul2 _ _ _ a _ 0).symm.trans (by rw [← levelWeight_smul, ← r, ← e]; exact wt_modularAction _ _ ψ hg hh _ 0))

theorem exists_scalar_levelWeight_one_mul {g : ModMatrix p} (hg : g.det ≠ 0) (l : ProjectiveLine3 p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * cuspRankOne 1 l u * 1 = cuspRankOne 1 (actOnLine g l) ((a • (1 : ModMatrix p)) *ᵥ u) := by
  have k : ∀ l : ProjectiveLine3 p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, cuspRankOne 1 l u = ε • vecMulVec (lineRep l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [levelWeight_none, lineRep, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [levelWeight_some, lineRep, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := mulVec_lineRep_eq_smul hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (actOnLine g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, levelWeight_smul, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem exists_triangular_weight_conjugation {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : ProjectiveLine3 p) : ∃ A : ModMatrix p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * cuspRankOne k l u * !![1, 0; 0, s] = cuspRankOne k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, levelWeight_none]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, levelWeight_some]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem ext_mul_left {g : ModMatrix p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => ext_eq_of_levelWeight_transport hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem ext_one_mul_projective_action {g : ModMatrix p} (hg : g.det ≠ 0) (ψ : LevelSubspace p) (l : ProjectiveLine3 p) :
    ext 1 (g * ψ) N₀ (actOnLine g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := exists_scalar_levelWeight_one_mul hg l
  exact ext_eq_of_levelWeight_transport hg (by simp) (by simpa using ha) e ψ

theorem IsAdmissibleData.constantLift_one_mul_projective (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) {g : ModMatrix p} (hg : g.det ≠ 0) (l : ProjectiveLine3 p) :
    cuspOrder 1 c (g * ψ) (actOnLine g l) = cuspOrder 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := exists_scalar_levelWeight_one_mul hg l
  exact H.constantLift_eq_of_weight_transport hψ hg (by simp) (by simpa using ha) (by simp) e

theorem ext_diagonal_conjugation {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := exists_triangular_weight_conjugation hs k l
  rw [LevelSubspace.mul_mul_eq_action]
  exact ext_eq_of_levelWeight_transport (by simpa using hs) (by simpa using hs) a e ψ

theorem IsAdmissibleData.constantLift_diagonal_conjugation (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    cuspOrder k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = cuspOrder k c ψ l := by
  obtain ⟨A, a, b, e⟩ := exists_triangular_weight_conjugation hs k l
  rw [LevelSubspace.mul_mul_eq_action]
  exact H.constantLift_eq_of_weight_transport hψ (by simpa using hs) (by simpa using hs) a b e

theorem bijective_chart_mul {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : ProjectiveLine3 p → ProjectiveLine3 p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem chartOrder_eq_of_reindex_mul {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    discriminantProductOrder n' = discriminantProductOrder n := by
  rw [discriminantProductOrder, ← (bijective_chart_mul hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [levelFactor_lineChartMatrix, lineLevel]

theorem errorSubspace_adjugate_iff (ψ : LevelSubspace p) (X : ModMatrix p) : LevelSubspace.IsOrthoOrMem ψ.adjugateMap X.adjugate ↔ LevelSubspace.IsOrthoOrMem ψ X :=
  or_congr (LevelSubspace.orthogonal_adjugate_iff ψ X) (and_congr (Eq.congr_left (LevelSubspace.finrank_map_adjugate ψ)) (LevelSubspace.adjugate_mem_map_iff ψ X))

theorem ext_adjugate_swap : ext 0 ψ.adjugateMap N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.adjugateMap N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (adjugate_levelWeight_one l u ▸ errorSubspace_adjugate_iff ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (errorSubspace_adjugate_iff ψ _)) rfl rfl⟩

theorem IsAdmissibleData.constantLift_adjugate_swap (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) :
    cuspOrder 0 c ψ.adjugateMap = cuspOrder 1 c ψ ∧ cuspOrder 1 c ψ.adjugateMap = cuspOrder 0 c ψ ∧ cuspOrder 1 c ψ none = cuspOrder 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [cuspOrder, ← adjugate_levelWeight_one, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, cuspOrder]
  · rw [cuspOrder, ← adjugate_levelWeight_zero, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, cuspOrder]
  · rw [cuspOrder, cuspOrder, ← H.smul5 hψ (det_levelWeight _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [levelWeight_none]

theorem IsAdmissibleData.scaled_second_chart_factor_smul (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * cuspOrder 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      scaledDiscriminantProduct 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * cuspOrder 0 c ψ none) * scaledDiscriminantProduct 1 c ψ N₀ τ := by
  rw [← (H.constantLift_adjugate_swap hψ).2.2, ← (H.constantLift_adjugate_swap (hψ.left (det_reduce_sl2_ne_zero g))).2.2, scaledDiscriminantProduct, scaledDiscriminantProduct, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact scaled_chartProduct_smul g (n := cuspOrder 1 c ψ + ext 1 ψ N₀) (n' := cuspOrder 1 c (reduceMod p g.1 * ψ) + ext 1 (reduceMod p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.constantLift_one_mul_projective hψ (det_reduce_sl2_ne_zero g), ext_one_mul_projective_action (det_reduce_sl2_ne_zero g)]) τ

theorem zpow_neg_chartOrder_eq_prod {T : ℂ} (hT : T ≠ 0) (n : ProjectiveLine3 p → ℕ) :
    T ^ (-discriminantProductOrder n) = ∏ l, (T ^ ((p : ℤ) - lineLevel l)) ^ n l := by
  have k : ∀ s : Finset (ProjectiveLine3 p), T ^ (-∑ l ∈ s, n l * ((levelFactor (cuspMatrix l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - lineLevel l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        levelFactor_lineChartMatrix]
      congr 2
      ring
  exact k _

theorem normalized_chartProduct_eq_prod (n : ProjectiveLine3 p → ℕ) (τ : ℍ) : qParam p τ ^ (-discriminantProductOrder n) * discriminantRatioProduct n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - lineLevel l) * discriminantAtLine l τ / ModularForm.discriminant τ) ^ n l := by
  rw [zpow_neg_chartOrder_eq_prod (qParam_ne_zero _), discriminantRatioProduct, ← Finset.prod_mul_distrib]
  simp only [chartRatio_eq_discriminant_div, mul_div_assoc, mul_pow]

theorem hasSum_powerSeries_finset_prod {ι : Type} (s : Finset ι) {V : ι → PowerSeries (cyclotomicIntegers p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : cyclotomicIntegers p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : cyclotomicIntegers p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (cyclotomicIntegers p)) :
      cyclotomicIntegers p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem exists_equivariant_chart_series : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (cyclotomicIntegers p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : cyclotomicIntegers p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-discriminantProductOrder n) * discriminantRatioProduct n τ)) ∧
    ∀ (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (s : ZMod p), s ≠ 0 → σ (zetaP p) = zetaP p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := exists_unit_qExpansion_galois (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [normalized_chartProduct_eq_prod]
    exact hasSum_powerSeries_finset_prod _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using hasSum_powerSeries_finset_prod (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (bijective_chart_mul hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem IsAdmissibleData.exp_logTail_eq (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (τ : ℍ) :
    Complex.exp (24 * singleLogTail 0 c ψ τ) * qParam p τ ^ discriminantProductOrder (cuspOrder 0 c ψ) =
      discriminantRatioProduct (cuspOrder 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    singleLogTail, exp_log_product_eq _ (fun l => cuspOrder 0 c ψ l) (c ψ 0 0)
    (fun l => H.constantLift_eq_coeff hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    normalized_chartProduct_eq_prod, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.constantLift_eq_coeff hψ, ↓reduceIte, upperTriangular]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.smul5 hψ (det_levelWeight _ _ _) hb]
        simp [ha, projectivePoint, levelWeight_none]
    · rw [if_neg (fun h => ha h.1), ← H.smul5 hψ (det_levelWeight _ _ _) ha]
      simp [ha, projectivePoint, levelWeight_some, mul_div_cancel₀]

end LargeGaloisImages.E
