/- Reading edition
Uses counting of lattice cells with bounded integral matrices to find a Galois conjugate
accumulation point, with elementary real power estimates, yielding the operator
anticommutator statement from height bounds.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.A.ArcReductionAndIsogenyBounds
import P.AdditionalResults.C.CurveFinitenessFromLevelBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink ModularFiniteness.Z.ArcReductionAssembly
open ModularFiniteness.Z (hasModularRankAtMost GradedPairingData baseChangeGenerators)

namespace EffectiveModularRelations.AccumulationCounting

noncomputable section

theorem isAlgebraic_and_minpoly_degree_le {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hPMapNe : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hPMapNe, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := ModularUnlikelyIntersections.C.Isogeny.is_algebraic_and_minpoly_degree_le K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hPMapNe

theorem exists_conjugate_accumulation_point {n : ℕ} (K0 : IntermediateField ℚ ℂ) (generators6 : Finset (MvPolynomial (Fin n) K0))
    (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (ε countConstant : ℝ)
    (hCellBound4 : ∀ T' : ℝ, 1 ≤ T' → ∀ CellAssignment : Finset (Fin n → ℂ),
      (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          ModularFiniteness.IsModularIncidence (baseChangeGenerators generators6) a fiberTranslationCentralizer g z) →
      countConstant * T' ^ ε < (CellAssignment.card : ℝ) → ∃ p ∈ CellAssignment, HasAlgebraicMobiusAccumulation (baseChangeGenerators generators6) a fiberTranslationCentralizer p)
    (hyPos : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range hyPos)))
    (hRect3 : GradedPairingData T fiberTranslationCentralizer a hyPos) (hVanish37 : ∀ F ∈ generators6, MvPolynomial.aeval hyPos F = 0)
    (levelDet : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, ModularUnlikelyIntersections.IsModularRelated (levelDet i) (hyPos (a i)) (hyPos i)) (hSqBound3 : ∀ i ∈ fiberTranslationCentralizer, 2 ≤ levelDet i)
    (hNX : ∀ i, (levelDet i : ℝ) ≤ X)
    (hineq : countConstant * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range hyPos)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ HasAlgebraicMobiusAccumulation (baseChangeGenerators generators6) a fiberTranslationCentralizer p ∧
      ModularFiniteness.jMap p = fun i => σ (hyPos i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range hyPos) with hSlopeDef2
  have hGenMem : ∀ i, hyPos i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let embCoords : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨hyPos i, hGenMem i⟩
  have hEmbExt : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, embCoords ι = fun i => σ (hyPos i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := ModularUnlikelyIntersections.C.galois_inputs_hold.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨hyPos i, hGenMem i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => exists_fundamental_preimage w
  choose liftCoord2 hCoordProp hCoord4 hCoordAux6 hRightInverse using hlift
  let coordMap : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => liftCoord2 (y i)
  have hLeftInv : ∀ y, ModularFiniteness.jMap (coordMap y) = y := fun y => funext fun i => hRightInverse (y i)
  let CellAssignment : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => coordMap (embCoords ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => coordMap (embCoords ι)) := by
    intro ι ι' h
    have h1 : embCoords ι = embCoords ι' := by
      have h2 := congrArg ModularFiniteness.jMap h
      simp only [hLeftInv] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hSlopeDef2 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (CellAssignment.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have hMatrixExists : ∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        ModularFiniteness.IsModularIncidence (baseChangeGenerators generators6) a fiberTranslationCentralizer g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := hEmbExt ι
    have hRelation : ∀ i, ModularUnlikelyIntersections.IsModularRelated (levelDet i) (embCoords ι (a i)) (embCoords ι i) := by
      intro i
      rw [hσ]
      exact ((ModularFiniteness.Z.ComplexAutomorphisms2.aut_preserves_modular_holds σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ModularUnlikelyIntersections.J.IsPrimitiveMatrix g ∧ g.det = (levelDet i : ℤ) ∧
        ModularUnlikelyIntersections.IsPosDetMobiusImage g (coordMap (embCoords ι) (a i)) (coordMap (embCoords ι) i) := by
      intro i
      have h1 : ModularUnlikelyIntersections.IsModularRelated (levelDet i) (ModularUnlikelyIntersections.jComplex (coordMap (embCoords ι) (a i))) (ModularUnlikelyIntersections.jComplex (coordMap (embCoords ι) i)) := by
        rw [← jFunction_eq3 (hCoordProp _), ← jFunction_eq3 (hCoordProp _)]
        show ModularUnlikelyIntersections.IsModularRelated (levelDet i) (ModularFiniteness.jComplex (liftCoord2 (embCoords ι (a i)))) (ModularFiniteness.jComplex (liftCoord2 (embCoords ι i)))
        rw [hRightInverse, hRightInverse]
        exact hRelation i
      exact ModularUnlikelyIntersections.J.mobius_of_isogeny_spec (levelDet i) _ _ (hCoordProp _) (hCoordProp _) h1
    choose matInt hLiftEq26 hDetEq9 hDetPos6 using hg
    have hDetEq : ∀ i, ((matInt i).map (Int.cast : ℤ → ℝ)).det = (levelDet i : ℝ) := by
      intro i
      have h := hDetEq9 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((matInt i 0 0 * matInt i 1 1 - matInt i 0 1 * matInt i 1 0 : ℤ)) : ℝ) = ((levelDet i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((matInt i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * coordMap (embCoords ι) (a i) +
        ((((matInt i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        coordMap (embCoords ι) i * (((((matInt i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * coordMap (embCoords ι) (a i) +
          ((((matInt i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (hDetPos6 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (matInt i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨matInt i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨hCoord4 _, hCoordAux6 _, hCoordProp _, ?_, heqR i, fun hi => ⟨hRect3.2.1 i hi, ?_⟩⟩⟩
    · have hb := fundamental_domain_entry_bound ((matInt i).map (Int.cast : ℤ → ℝ)) (coordMap (embCoords ι) (a i)) (coordMap (embCoords ι) i)
        (fun r s => ⟨matInt i r s, rfl⟩) (by rw [hDetEq]; exact_mod_cast (by
          have := (hDetPos6 i).1; rw [hDetEq9 i] at this; exact_mod_cast this))
        (hCoord4 _) (im_ge_sqrt_three_half (hCoordProp _) (hCoord4 _) (hCoordAux6 _)) (hCoord4 _)
        (im_ge_sqrt_three_half (hCoordProp _) (hCoord4 _) (hCoordAux6 _)) (heqR i) r s
      rw [hDetEq] at hb
      have hNNonneg : (0 : ℝ) ≤ levelDet i := Nat.cast_nonneg _
      have hsq : (levelDet i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hNNonneg (hNX i) 2
      linarith
    · exact mem_commonZeros_of_vanish generators6 _ (by
        rw [hLeftInv, hσ]
        intro F hF
        rw [aeval_algHom2, hVanish37 F hF, map_zero])
    · rw [hDetEq]
      have := (hDetPos6 i).1
      rw [hDetEq9 i] at this
      exact_mod_cast this
    · have hai := hRect3.2.1 i hi
      have hM := hDetPos6 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (matInt i).det := by rw [hDetEq9 i]; exact_mod_cast hSqBound3 i hi
      have := lower_left_ne_zero_of_fixed (matInt i) (coordMap (embCoords ι) i) (hCoordProp _) (hLiftEq26 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have hOneLeTenXSq : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : countConstant * (10 * X ^ 2) ^ ε < (CellAssignment.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := hCellBound4 _ hOneLeTenXSq CellAssignment hMatrixExists hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := hEmbExt ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact hCoordProp _
  · rw [← hι, hLeftInv, hσ]

theorem rpow_inv_four_le_two_sqrt (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hKappaNe : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem mul_rpow_lt_of_large (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have hProdNonneg : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have hDPos : 0 < d := lt_of_le_of_lt hProdNonneg hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) hDPos.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rpow_inv_four_le_two_sqrt _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd hDPos]
  exact lt_of_pow_lt_pow_left₀ 2 hDPos.le h2

theorem anticommutators_of_height_bounds (hBaseEstimate3 : EffectiveZilberPink.CMHeightBounds) : OperatorAnticommutators := by
  intro A B ν n δ D r K x generators6 hH hFG hδ halg hDeg hrn hVanish37
  classical
  obtain ⟨genSet, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have hKSub : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, fiberTranslationCentralizer, a⟩, hTSpec, hRect3⟩ := exists_rectangle_of_rank x r hDeg
  have hTCardLe : T.card ≤ r := hTSpec
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have hFinrankPos : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have hAlgDeg : ∀ i, IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) (x i) ∧ (minpoly (ModularUnlikelyIntersections.C.DescentData t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := isAlgebraic_and_minpoly_degree_le K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact hKSub _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := hBaseEstimate3 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc genSet t ht (D * d)
  have hFormula2 := hRect3
  obtain ⟨hCMIff, hDescr, -, hoff⟩ := hFormula2
  have hN : ∀ i, ∃ N : ℕ, ModularUnlikelyIntersections.IsModularRelated N (x (a i)) (x i) ∧ (i ∈ fiberTranslationCentralizer → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound2 B := by
    intro i
    by_cases hi : i ∈ fiberTranslationCentralizer
    · have hai : a i = i := hDescr i hi
      obtain ⟨N, hN2, hNRel, hNSpec⟩ := (hL.2 (x i) (hAlgDeg i).1 (hAlgDeg i).2 ((hCMIff i).1 hi)).2
      exact ⟨N, by rw [hai]; exact hNSpec, fun _ => hN2, hNRel⟩
    · obtain ⟨-, hac, N, hNProp⟩ := hoff i hi
      have hNotSpecial : ¬ ModularUnlikelyIntersections.IsCM2 (x (a i)) := fun h => hac ((hCMIff (a i)).2 h)
      exact ⟨N, hNProp, fun h => absurd h hi,
        hL.1 _ _ N (hAlgDeg (a i)).1 (hAlgDeg i).1 (hAlgDeg (a i)).2 (hAlgDeg i).2 hNotSpecial hNProp⟩
  choose levelDet hXAux10 hIndexProp2 hOffDiag4 using hN
  obtain ⟨i0, -, hI0NotMem⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have hOneLeD : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hOneLeAck : 1 ≤ ackermannBound2 B := Nat.one_le_iff_ne_zero.2 (by unfold EffectiveZilberPink.ackermannBound2; positivity)
  have hOneLeDd : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases hImLe5 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, levelDet i0, ?_, hXAux10 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hImLe5
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (levelDet i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * ackermannBound2 B) : ℕ) : ℝ) := by
        calc (levelDet i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound2 B := hOffDiag4 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ ackermannBound2 B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * ackermannBound2 B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ fiberTranslationCentralizer
      · exact hIndexProp2 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) hI0NotMem
  · right
    push_neg at hImLe5
    have hTotalDegree : ∀ G ∈ baseChangeGenerators generators6, G.totalDegree ≤ δ := by
      intro G hG
      simp only [ModularFiniteness.Z.baseChangeGenerators, Finset.mem_image] at hG
      obtain ⟨polyG, hDefG, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) polyG).totalDegree ≤ polyG.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (hVanish37 polyG hDefG).1
    have hCellBound4 : ∀ T' : ℝ, 1 ≤ T' → ∀ CellAssignment : Finset (Fin n → ℂ),
        (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            ModularFiniteness.IsModularIncidence (baseChangeGenerators generators6) a fiberTranslationCentralizer g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * ackermannBound2 B : ℕ) : ℝ)) < (CellAssignment.card : ℝ) →
          ∃ p ∈ CellAssignment, HasAlgebraicMobiusAccumulation (baseChangeGenerators generators6) a fiberTranslationCentralizer p :=
      fun T' hT' CellAssignment hTCond hlt => hH.scale2 n le_rfl δ (baseChangeGenerators generators6) a fiberTranslationCentralizer T' CellAssignment hTotalDegree hT' hTCond hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound2 B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound2 B) ^ 2) ^
        ((1 : ℝ) / ((4 * ackermannBound2 B : ℕ) : ℝ)) < (d : ℝ) := by
      have := mul_rpow_lt_of_large (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (ackermannBound2 B) hOneLeAck hA1 hOneLeD (Nat.cast_nonneg _) hImLe5
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, hPSpec, hacc, hAccExtra⟩ := exists_conjugate_accumulation_point K generators6 T fiberTranslationCentralizer a _ _ hCellBound4 x hfd hRect3
      (fun F hF => (hVanish37 F hF).2) levelDet _ hX hXAux10 hIndexProp2 hOffDiag4 hineq
    exact ⟨σ, T, fiberTranslationCentralizer, a, p, hTCardLe, hRect3, hPSpec, hacc, hAccExtra⟩

end

end EffectiveModularRelations.AccumulationCounting

namespace EffectiveModularRelations

theorem anticommutators_of_isogeny_and_heights : EffectiveZilberPink.IsogenyEntryBound → EffectiveZilberPink.CMHeightBounds → OperatorAnticommutators := fun _ h => EffectiveModularRelations.AccumulationCounting.anticommutators_of_height_bounds h

end EffectiveModularRelations
