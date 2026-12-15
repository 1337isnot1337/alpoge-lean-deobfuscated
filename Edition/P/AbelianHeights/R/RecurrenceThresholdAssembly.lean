/- Reading edition
Bounds the auxiliary degree and iterated growth quantities, then combines the linearity,
separation, product and Cramer hypotheses to prove the recurrence threshold reduction.
-/

module
public import P.AbelianHeights.A.AuxiliaryRelationHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SubstitutionHeightReduction

open Height MvPolynomial Module NumberField ArithmeticCore.V.Vojta

theorem auxDegree_bounds {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ auxDegree2 g n ∧
      2 * (n + 1) * D ≤ auxDegree2 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have hG4Le : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have hG7Le : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have hMulG3 := Nat.mul_le_mul_left (n + 1) hg3
  have hMulIter := Nat.mul_le_mul_left (n + 1) hG4Le
  have hMulGBound := Nat.mul_le_mul_left (n + 1) hG7Le
  unfold auxDegree2
  constructor
  · nlinarith
  · nlinarith

theorem recurrence_size_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + auxDegree2 g n + M) +
      recurrenceIndexCard g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.thousand_le_iterate b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.le_growth_iterate 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.le_growth_iterate 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.add_le_iterate 2 b)
  have hG4Iter3 : g ^ 4 ≤ G^[3] b := hG.twice_pow_le hgb (c 4 (by norm_num) 2 le_rfl)
  have hG3Iter3 : g ^ 3 ≤ G^[3] b := hG.twice_pow_le hgb (c 3 (by norm_num) 2 le_rfl)
  have hFourG4 : 4 * g ^ 4 ≤ G^[4] b := hG.val_prod_le_add (c 4 (by norm_num) 3 (by norm_num)) hG4Iter3
  have hDIter4 : D ≤ G^[4] b := hD.trans (hG.val_prod_le_add (c 2 (by norm_num) 3 (by norm_num)) hG3Iter3)
  have ThetaTensorPowerProperties : D + 1 ≤ G^[5] b := hG.val_add_le hDIter4 (c 1 (by norm_num) 4 (by norm_num))
  have hEightG4 : 8 * g ^ 4 ≤ G^[4] b := hG.val_prod_le_add (c 8 (by norm_num) 3 (by norm_num)) hG4Iter3
  have hEightG4Succ : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.val_add_le hEightG4 (c 1 (by norm_num) 4 (by norm_num))
  have hTwoNSucc : 2 * (n + 1) ≤ G^[3] b := hG.val_prod_le_add (c 2 (by norm_num) 2 le_rfl) hn1
  have hProdBound : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.val_prod_le_add (hG.up hTwoNSucc (by norm_num)) hEightG4Succ
  have hSizeLe7 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.val_prod_le_add hProdBound (hG.up hDIter4 (by norm_num))
  have hSizeSuccLe : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.val_add_le hSizeLe7 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.val_add_le hgb (c 1 (by norm_num) 2 le_rfl)
  have hSuccPow8 : (g + 1) ^ 8 ≤ G^[4] b := hG.twice_pow_le g1 (c 8 (by norm_num) 3 (by norm_num))
  have hHundredPow8 : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.val_prod_le_add (c 100 (by norm_num) 4 (by norm_num)) hSuccPow8
  have hn' : auxDegree2 g n ≤ G^[6] b := hG.val_prod_le_add hHundredPow8 (hG.up hn1 (by norm_num))
  have hb' : g + auxDegree2 g n + M ≤ G^[8] b :=
    hG.val_add_le (hG.val_add_le (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + auxDegree2 g n + M) ≤ G^[10] b :=
    hG.val_prod_le_add (hG.up hSizeSuccLe (by norm_num)) (hG.growth_le_step hb')
  have card_prod_le_T : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.val_prod_le_add ha hb)
  have card_fun_le_T : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.twice_pow_le hb ha)
  have instCardFin : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have hCardFun : Nat.card (Fin g → Fin M) ≤ G^[3] b := card_fun_le_T (instCardFin hgb) (instCardFin hMb)
  have hCardFrame : Nat.card (ThetaCharacteristic g M) ≤ G^[4] b := card_prod_le_T hCardFun hCardFun
  have hCardLeIter : Nat.card (EvenChar g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans hCardFrame
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × EvenChar g M →
      Fin (D + 1)) ≤ G^[7] b :=
    card_fun_le_T (instCardFin (hG.up hProdBound le_rfl)) (card_fun_le_T (card_prod_le_T (instCardFin hFourG4) hCardLeIter) (instCardFin ThetaTensorPowerProperties))
  have hCardFrameFun : Nat.card (Fin (4 * g ^ 4) → ThetaCharacteristic g M × ThetaCharacteristic g M) ≤ G^[6] b :=
    card_fun_le_T (instCardFin (hG.up hFourG4 (by norm_num))) (card_prod_le_T hCardFrame hCardFrame)
  have hCardBig : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → EvenChar g M) ×
      Fin g) ≤ G^[8] b :=
    card_fun_le_T (instCardFin hSizeLe7) (card_prod_le_T (instCardFin (hG.up hFourG4 (by norm_num)))
      (card_prod_le_T (card_fun_le_T (instCardFin (hG.up hgb (by norm_num))) hCardLeIter) (instCardFin (hG.up hgb (by norm_num)))))
  have hS : recurrenceIndexCard g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    card_prod_le_T (hG.up T1 (by norm_num)) (card_prod_le_T (hG.up hCardFrameFun (by norm_num)) hCardBig)
  exact hG.up (hG.val_add_le t1 hS) (by norm_num)

theorem recurrence_threshold_reduction2 (hL : HarmonicPairingLinear) (hS : TensorSeparation) (hP : TensorFunctionalProduct)
    (hC : CramerSubstitutionIdentity) : SubstitutionHeightReduction := by
  intro M₁ G G' hGG' hsep hGSpec hAux g n hg
  obtain ⟨hpos, hDerivNe⟩ := hsep g (auxDegree2 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ hLambda D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨hAuxDegLower, hAuxDegUpper⟩ := auxDegree_bounds (n := n) hD
  have hconst := recurrence_size_le_growth_iterate hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, hAuxSpec⟩ := (hAux g (auxDegree2 g n) hg).2 M hM hdvd τ hτ L i y hy
  have hKeyBound := exists_aux_relation_height_bound hL hS hP hC (n' := auxDegree2 g n) (m := m) hτ i H Λ
    hLambda hD0 Ψ hΨ hhom (by omega)
    (hDerivNe M hM hdvd τ hτ L i y hy)
    ((hGSpec g (auxDegree2 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have hDetProp : isScaledEmbedding i (fun E : Fin g → EvenChar g M =>
      gradientThetaDet M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [gradientDet_eq_det_mul i hLambda E]⟩
  have hAuxIneq := hAuxSpec _ hDetProp
  have hLogHeightNonneg : 0 ≤ logHeight y := logHeight_nonneg _
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (auxDegree2 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (auxDegree2 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ hAuxDegUpper
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have hLogLeSelf : Real.log (recurrenceIndexCard g M D m) ≤ recurrenceIndexCard g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have hSizeBound : ((m * D + 1 : ℕ) : ℝ) * G (g + auxDegree2 g n + M) + recurrenceIndexCard g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hAuxIneq) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε hLogHeightNonneg
  have hMulBound := mul_le_mul_of_nonneg_right (by linarith [hSizeBound, hLogLeSelf] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + auxDegree2        g n + M) + Real.log (recurrenceIndexCard g M D m) ≤ G' (g + n + M)) hFinrankNonneg
  have hLeMulM : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hFinrankNonneg) hm1
  push_cast at hKeyBound hMulBound
  have hMainIneq : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * coefficientLogHeight (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × EvenChar g M) L) := by
    linarith
  exact le_of_mul_le_mul_left hMainIneq (by linarith)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SubstitutionHeightReduction
