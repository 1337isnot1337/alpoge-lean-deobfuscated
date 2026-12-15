/- Reading edition
Combines auxiliary place sum reduction with imported model estimates, bounding the
auxiliary exponent and subsequent parameters by iterates of a growth function.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory NumberField Module StatementData Height ArithmeticCore.V
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.AuxiliaryTower (FrameExponentData StageSizeCondition)
open ArithmeticCore.V.Vojta (Good Bounded2 ImportedModelSize)

private def towerSizeBound (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem bounded_mono229 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem imported_model_size_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ImportedModel γ s Φ B}
    {g g' : ℕ} (h : ImportedModelSize g 𝓜) (hg : g ≤ g') : ImportedModelSize g' 𝓜 :=
  ⟨h.1.trans hg, bounded_mono229 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => bounded_mono229 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => bounded_mono229 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => bounded_mono229 (h.2.2.2.2 β) hg⟩

private theorem le_iterate_of_le4 {G : ℕ → ℕ} (hG : Good G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.le_growth_iterate i b)

private theorem two_le_succ_iterate {G : ℕ → ℕ} (hG : Good G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.add_two_le_growth (G^[i] b)
  omega

private theorem add_le_next_iterate_of_right_le {G : ℕ → ℕ} (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.val_add_le hx (hG.up hy hji)

private theorem add_le_next_iterate_of_left_le {G : ℕ → ℕ} (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.val_add_le (hG.up hx hji) hy

private theorem auxiliary_exponent_le_seventh_iterate {G : ℕ → ℕ} (hG : Good G) {g D c s m b : ℕ} (hg : g ≤ b) (hDAddLe2 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : towerSizeBound g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact hDAddLe2.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := add_le_next_iterate_of_right_le hG h1 (le_iterate_of_le4 hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.val_add_le h2 ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_iterate b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.val_prod_le_add h3 (le_iterate_of_le4 hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.val_prod_le_add h4 (le_iterate_of_le4 hG hg 4)
  have hBoundSix : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.val_add_le h5 (two_le_succ_iterate hG 4 b)
  exact hG.val_prod_le_add (le_iterate_of_le4 hG hg 6) hBoundSix

private theorem nested_growth_bounds_of_seventh_bound {G : ℕ → ℕ} (hG : Good G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have hGlLe : g + l ≤ G^[8] b := add_le_next_iterate_of_left_le hG (le_iterate_of_le4 hG hg 0) hl (by norm_num)
  have hGLeIter4 : G (g + l) ≤ G^[9] b := hG.growth_le_step hGlLe
  have hPowerLowerBound : g + G (g + l) ≤ G^[10] b := add_le_next_iterate_of_left_le hG (le_iterate_of_le4 hG hg 0) hGLeIter4 (by norm_num)
  exact ⟨hGLeIter4, hPowerLowerBound, hG.growth_le_step hPowerLowerBound⟩

private theorem three_mul_prod_add_four_le_fifth {G : ℕ → ℕ} (hG : Good G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.val_prod_le_add ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_iterate b)) (le_iterate_of_le4 hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.val_prod_le_add h2 (le_iterate_of_le4 hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_iterate b)) (by norm_num)
  exact hG.val_add_le h3 h4

private theorem combined_growth_le_nineteenth_iterate {G : ℕ → ℕ} (hG : Good G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (hKAddLe : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨hGLeIter4, hPowerLowerBound, -⟩ := nested_growth_bounds_of_seventh_bound hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) hGLeIter4
  have hW : W ≤ G^[9] g' := le_trans (by omega) hGLeIter4
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.val_add_le hW ((by norm_num : 1 ≤ 2).trans (two_le_succ_iterate hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ three_mul_prod_add_four_le_fifth hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := add_le_next_iterate_of_left_le hG (le_iterate_of_le4 hG le_rfl 0) hPowerLowerBound (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := add_le_next_iterate_of_right_le hG s1 hl (by norm_num)
  have hBoundD : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := add_le_next_iterate_of_right_le hG s2 hD' (by norm_num)
  have hBoundKA : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    add_le_next_iterate_of_right_le hG hBoundD (add_le_next_iterate_of_left_le hG hk hA' (by norm_num)) (by norm_num)
  have hBoundC : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := add_le_next_iterate_of_right_le hG hBoundKA hC' (by norm_num)
  have hBoundW : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := add_le_next_iterate_of_right_le hG hBoundC hW (by norm_num)
  have hBoundSucc : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.val_add_le hBoundW ((by norm_num : 1 ≤ 2).trans (two_le_succ_iterate hG 15 g'))
  exact hG.up (hG.growth_le_step hBoundSucc) (by norm_num)

private theorem three_mul_add_one_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem imported_model_place_sum_of_auxiliary : importedModelRelationStep := by
  intro hWeightedLogSumBound hTransfer G G' hG hRatCase hModelEstimate γ Φ B _ _ _ s 𝓜 I g δ C hs htSpec hModelData hDetProd hδ hC
  have hGProp : Good G := hG.1
  obtain ⟨D, c₀, hDAddLe2, hCZeroSpec⟩ := hRatCase γ Φ B s 𝓜 g hs hDetProd
  have hsg : s ≤ g := by have := hDetProd.1; omega
  have hCardLe : Fintype.card Φ ≤ g := by have := hDetProd.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMaxCLe : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, hlDef⟩ : ∃ l, l = towerSizeBound g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [hlDef, towerSizeBound]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left hMaxCLe hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, hParamSpec, hn, hkSpec3⟩ := hCZeroSpec l
  have hGLeShift : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := hModelEstimate γ Φ B s 𝓜 I n k (g + G (g + l)) C htSpec hModelData (imported_model_size_mono hDetProd hGLeShift) hn
    (by omega) (hC.trans (by exact_mod_cast hGLeShift))
  refine ⟨e, he.trans (hG.le (nested_growth_bounds_of_seventh_bound hGProp le_rfl (hlDef ▸ auxiliary_exponent_le_seventh_iterate hGProp le_rfl hDAddLe2 hsg hCardLe)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have hlLeIter : l ≤ G^[7] g' := hlDef ▸ auxiliary_exponent_le_seventh_iterate hGProp (by omega) hDAddLe2 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ combined_growth_le_nineteenth_iterate hGProp (by omega) (by omega) (le_trans (by omega) hDAddLe2) hlLeIter (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : FrameExponentData Φ B s | κ.Admissible3 l c₀ W A}, Vojta.TransferCertificate.labelBoundedBy g₂ κ := by
    intro κ hκ
    obtain ⟨hKappaBound, hκ⟩ := hκ
    refine ⟨fun i => (hKappaBound i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have hgPrimeLe2 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', hRhoPos, hRhoSpec⟩ := hF {κ | κ.Admissible3 l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right hgPrimeLe2 hr0.le; linarith) hsize (hkSpec3 A I htSpec)
  have hRhoPos2 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have hDenomPos : (0 : ℝ) < 3 * W + 1 := by positivity
  have hDenomLeG : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := three_mul_add_one_le_growth3 hGProp g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have hGLeGReal : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have hOneLeGReal : 1 ≤ G' g' := by have := hGProp.lowerTail g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right hGLeGReal hRhoPos2.le
      linarith
    · rw [mul_one_div, le_div_iff₀ hDenomPos]; linarith
  intro F _ _ J c t ϑ v hDiscr hSetup hc hComparisonStep hv hDEstimate hW hELocal a b hSumAux
  have hUnit : IsUnit (evaluationHom2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDEstimate
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (htSpec F c t ϑ v hSetup hUnit hW hELocal).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hTransferBound⟩ :=
    hTransfer γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨hWeightedLogAux, hWeightedLogEstimate⟩ := hWeightedLogSumBound F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min hRhoPos2 (by positivity)
  have hMinLe : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have hInvLeOne : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one hDenomPos]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have hOneLeMinJ : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((hWeightedLogEstimate _).1).trans hDiscr
  have hJPos14 : 0 < J := by
    rcases le_or_gt J 0 with hJPos14 | hJPos14
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le hJPos14]
    · exact hJPos14
  have hThreeWAddOneLe : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := hOneLeMinJ.trans (mul_le_mul_of_nonneg_right hMinLe hJPos14.le)
    rw [one_div_mul_eq_div, le_div_iff₀ hDenomPos, one_mul] at h1
    exact h1
  have hMinJLeJ : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (hMinLe.trans hInvLeOne) hJPos14.le
    linarith
  have hMinMulJLe : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) hJPos14.le
  have hFE : fieldConstant2 F ≤ J := by
    rw [← hWeightedLogAux]
    exact (((hWeightedLogEstimate 1).2.2 _ hOneLeGReal).trans hDiscr).trans hMinJLeJ
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hLogHeightLe : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := hv f
    simp only [StatementData.ht] at h
    rw [div_le_iff₀ hFinrankPos] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg hJPos14.le hFinrankPos.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => hLogHeightLe f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSumHtLe : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (hv f).trans (mul_le_mul_of_nonneg_right hC hJPos14.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hACast : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have hAPos : (0 : ℝ) < A := by rw [hACast]; positivity
  have hRatioNonneg : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have hRatioLeOne : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one hAPos, hACast]; linarith
  have hWeightedLe : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hRatioNonneg
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left hRatioLeOne (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have hWFinrankLe : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left hThreeWAddOneLe hFinrankPos.le
    linarith
  have hJNonneg2 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hSumAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl hJNonneg2
  have hMulLe := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hRhoSpec F J c t ϑ v u a' b' (((hWeightedLogEstimate _).2.2 _ hG₂).trans (hDiscr.trans hMinMulJLe)) hSetup
    (fun g => (hc g).trans hMinMulJLe) hComparisonStep hv ?_ hDEstimate hW hELocal
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have hCOneCast : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [hCOneCast]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at hTransferBound
    linarith

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
