/- Reading edition
Defines the residue field of an ℝ≥0-valued field valuation with a total residue map,
proves it is additive, multiplicative and surjective on integral elements, and builds a
residue frame from a Gauss unit.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev ValResidueField (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def residueMap7 (w : Valuation F ℝ≥0) (f : F) : ValResidueField w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def constToValSubring (b : Valuation Ω ℝ≥0) (hb : IsResidueSetting L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.algebra_map_le_one c

noncomputable def constResidueAlgebra (b : Valuation Ω ℝ≥0) (hb : IsResidueSetting L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (ValResidueField w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (constToValSubring b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem residueMap_of_mem3 (a : w.valuationSubring) : residueMap7 w a = IsLocalRing.residue _ a := by
  rw [residueMap7, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem mem_maximalIdeal_iff2 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem residueMap_add4 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    residueMap7 w (f + f') = residueMap7 w f + residueMap7 w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [residueMap7, residueMap7, residueMap7, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem residueMap_mul4 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    residueMap7 w (f * f') = residueMap7 w f * residueMap7 w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [residueMap7, residueMap7, residueMap7, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem residueMap_eq_zero_iff2 {f : F} (hf : w f ≤ 1) : residueMap7 w f = 0 ↔ w f < 1 := by
  rw [residueMap7, dif_pos hf, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff2]

theorem residueMap_zero : residueMap7 w 0 = 0 :=
  (residueMap_eq_zero_iff2 w (by simp)).mpr (by simp)

theorem residueMap_surjective (y : ValResidueField w) : ∃ f, w f ≤ 1 ∧ residueMap7 w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, residueMap_of_mem3 w a⟩

theorem residueMap_algebraMap_of_close (b : Valuation Ω ℝ≥0) (hb : IsResidueSetting L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    residueMap7 w (algebraMap Ω F c) = IsLocalRing.residue _ (constToValSubring b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.le_one_of_sub_algebra_map_lt_one h
  rw [residueMap7, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff2]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem residueMap_aeval_eq_eval (b : Valuation Ω ℝ≥0) (hb : IsResidueSetting L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : GaussNormAxioms L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : IsCoefficientwiseReduction b P p') :
    residueMap7 w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (constToValSubring b hb w hw)) (residueMap7 w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have hDegLt : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra hNonzero
    rw [hb.const _ hNonzero] at h0
    exact lt_irrefl _ h0
  rw [h1, residueMap_of_mem3, map_sum, eval₂_eq_sum_range' _ hDegLt,
    show residueMap7 w z = IsLocalRing.residue _ ⟨z, hz⟩ from residueMap_of_mem3 w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← residueMap_of_mem3 w ⟨_, hc k⟩]
  exact congrArg (· * _) (residueMap_algebraMap_of_close w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem val_le_one_of_gaussUnit {z : F} (hw : IsGaussValuation2 b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem residue_generator_transcendental (hC : FunctionFieldInputs) (hP : GaussNormAxioms L b) (hBaseInput18 : GaussPointPolynomialNorm) (hb : IsResidueSetting L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IsGaussValuation2 b w z) :
    letI := constResidueAlgebra b hb w (fun c => (hw c).1)
    IsCurveFunctionField L (ValResidueField w) ∧ Transcendental L (residueMap7 w z) := by
  letI := constResidueAlgebra b hb w (fun c => (hw c).1)
  have hValAlgebraMap : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := val_le_one_of_gaussUnit w hw
  obtain ⟨hNotRoot, hNotAlg, hTransc2⟩ := hBaseInput18 L Ω F b hb w z hw
  have hAevalResidue : ∀ p' : Polynomial L, aeval (residueMap7 w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (constToValSubring b hb w hValAlgebraMap)) (residueMap7 w z) p' := fun p' => rfl
  have hTranscendental7 : Transcendental L (residueMap7 w z) := by
    intro halg
    obtain ⟨p', hpNe, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : gaussNorm2 b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => hpNe (hs.2.mpr h))
    have h1 := hNotRoot (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := residueMap_aeval_eq_eval w b hb hValAlgebraMap hP hz _ _ hr
    rw [← hAevalResidue, hp'] at h2
    have h3 := (residueMap_eq_zero_iff2 w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => hNotAlg (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.poleDegree Ω F z hnc).1
  have hind : ∀ s : Finset (ValResidueField w),
      LinearIndependent L⟮residueMap7 w z⟯ (fun i : s => (i : ValResidueField w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y hYBound hYAux using fun y : s => residueMap_surjective w (y : ValResidueField w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg hIndex
    by_contra hj0
    haveI : Nonempty s := ⟨hIndex⟩
    obtain ⟨p, q, hq, hpq⟩ := hTransc2 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p hIndex ≠ 0 := by
      intro h
      apply hj0
      have := (hpq hIndex).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨jMax, hj1⟩ := Finite.exists_max fun j => gaussNorm2 b (p j)
    obtain ⟨k, hk⟩ := hP.exists_gauss_norm_eq_weighted_coeff (p jMax)
    have hc0 : (p jMax).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc gaussNorm2 b (p hIndex) ≤ gaussNorm2 b (p jMax) := hj1 hIndex
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p jMax).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p jMax).coeff k)⁻¹ * p j
    have hGaussScale : ∀ j, gaussNorm2 b (P j) = (b ((p jMax).coeff k))⁻¹ * gaussNorm2 b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, gaussNorm2 b (P j) ≤ 1 := fun j => by
      rw [hGaussScale]
      calc (b ((p jMax).coeff k))⁻¹ * gaussNorm2 b (p j) ≤ (b ((p jMax).coeff k))⁻¹ * b ((p jMax).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have hGaussOne : gaussNorm2 b (P jMax) = 1 := by rw [hGaussScale, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have hCoeffNe : p' jMax ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' jMax)).2.mp h
      rw [hGaussOne] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p jMax).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [hNotRoot]; exact hP1 j
    have hSumEval : ∑ j, eval₂ ((IsLocalRing.residue _).comp (constToValSubring b hb w hValAlgebraMap)) (residueMap7 w z) (p' j) *
        (j : ValResidueField w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, hYBound j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (residueMap7 w) hsum'
      rw [e1, residueMap_of_mem3, map_sum, residueMap_zero] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← residueMap_of_mem3 w ⟨aeval z (P j), hwP j⟩, ← residueMap_of_mem3 w ⟨Y j, hYBound j⟩]
      exact congrArg₂ (· * ·) (residueMap_aeval_eq_eval w b hb hValAlgebraMap hP hz _ _ (hp' j)).symm (hYAux j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (residueMap7 w z)) (p' j)) (by
      rw [← hSumEval]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) jMax
    apply hTranscendental7
    refine ⟨p' jMax, hCoeffNe, ?_⟩
    have := congrArg (algebraMap L⟮residueMap7 w z⟯ (ValResidueField w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮residueMap7 w z⟯ (ValResidueField w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮residueMap7 w z⟯ (ValResidueField w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.baseClosed, hb.char, ⟨_, hTranscendental7, inferInstance⟩⟩, hTranscendental7⟩

theorem exists_residue_frame_witness (hC : FunctionFieldInputs) (hP : GaussNormAxioms L b) (hBaseInput18 : GaussPointPolynomialNorm) (hb : IsResidueSetting L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IsGaussValuation2 b w z) :
    letI := constResidueAlgebra b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (ValResidueField w) (ValResidueField w), D (residueMap7 w z) = 1 := by
  letI := constResidueAlgebra b hb w (fun c => (hw c).1)
  obtain ⟨hMain, hTranscendental7⟩ := residue_generator_transcendental w hC hP hBaseInput18 hb z hw
  exact hC.valMul2 L (ValResidueField w) (residueMap7 w z) fun c h => hTranscendental7 (h ▸ isAlgebraic_algebraMap c)

noncomputable def residueFrame (hC : FunctionFieldInputs) (hP : GaussNormAxioms L b) (hBaseInput18 : GaussPointPolynomialNorm) (hb : IsResidueSetting L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IsGaussValuation2 b w z) : @Frame L (ValResidueField w) _ _ (constResidueAlgebra b hb w (fun c => (hw c).1)) :=
  letI := constResidueAlgebra b hb w (fun c => (hw c).1)
  ⟨residueMap7 w z, Classical.choose (exists_residue_frame_witness w hC hP hBaseInput18 hb z hw),
    Classical.choose_spec (exists_residue_frame_witness w hC hP hBaseInput18 hb z hw)⟩

end

theorem reduction_of_standard_charts_holds : ReductionOfStandardCharts := by
  intro hC hP hAux hBaseInput18 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have hValAlgebraMap : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : NodalConfiguration L :=
    { ι := ι
      K := fun i => ValResidueField (v i)
      alg := fun i => constResidueAlgebra b hb (v i) (fun c => (hg i c).1)
      saturated_of_lift_base := fun i => (residue_generator_transcendental (v i) hC hPK hBaseInput18 hb (z i) (hg i)).1
      X := fun i => residueFrame (v i) hC hPK hBaseInput18 hb (z i) (hg i)
      other4 := id
      pos := inferInstance
      mapEq := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => residueMap7 (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := hValAlgebraMap
      inj := hinj
      mulLe := fun i f f' hf hf' => residueMap_add4 (v i) hf hf'
      addLe := fun i f f' hf hf' => residueMap_mul4 (v i) hf hf'
      chartRegular := fun i c => residueMap_of_mem3 (v i) (constToValSubring b hb (v i) (hValAlgebraMap i) c)
      regularMem := fun i f hf => residueMap_eq_zero_iff2 (v i) hf
      evaluate3 := fun i y => residueMap_surjective (v i) y
      frame := fun i => ⟨val_le_one_of_gaussUnit (v i) (hg i), rfl⟩ }

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
