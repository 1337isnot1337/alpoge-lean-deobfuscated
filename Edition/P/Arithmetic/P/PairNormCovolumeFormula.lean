/- Reading edition
Establishes, from norm axioms and weight hypotheses, that the combined pair norm has a
Galois orthonormal basis and that its average log covolume equals twice the base covolume
minus a twist correction.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.G.GaloisTransportOfAgreementSets

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField BlockPairBasis
open scoped NNReal

theorem pair_norm_covolume_formula : PairCovolumeReduction := by
  intro hA embedding_properties hCut hGaloisCompat hTransport
  unfold PairNormCovolume ForAllTransportData
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨hDegreeA, heProp2, hThird, hDegreeTransfer, hDegreeComparison, hExtension11⟩ := hGaloisCompat L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hScaleProp : IsAdmissiblePlaceFunction (symmetricScale N σ) := (embedding_properties L Ω t hB N).1 σ hT.hSemilinear2
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨hExtSpec, hExtensionSpec5⟩ := hExtension11 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => galois_conj_mem_of_le hNN' hG σ hc
  have hloc := hTransport L Ω t hB N σ V V' r j ν ν' e hT
  have hDegProd := hA.degree L Ω t hB (V × V') V V
  have valuedInvariant := hA.degree L Ω t hB V V' V
  have hDegreeData3 := hA.degree L Ω t hB V' V V
  have hμ : HasGaloisOrthonormalBasis (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      avgLogCovolume (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        avgLogCovolume ν (.span Ω (Set.range e)) + avgLogCovolume ν' (.span Ω (Set.range (j ∘ e))) :=
    valuedInvariant.prod ν ν' _ _ hT.degreeSub heProp2
  have hP : HasGaloisOrthonormalBasis (pairTensorNorm N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, blockPairTuple j e, span_blockPairTuple j e,
      independent_sections_of_pair hNN' hσ hT.hFixed66 hT.ind hDegreeA hExtSpec hExtensionSpec5 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := valuedInvariant.basis ν r e hT.degreeSub hT.ind
    obtain ⟨-, -, -, h₂⟩ := hDegreeData3.basis ν' r (j ∘ e) heProp2 hDegreeA
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) hScaleProp.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, hPRest⟩ := hp b hb
    refine (isOrthonormal_blockPairTuple hb₁ hb₂).congr fun p hp => ?_
    rw [span_blockPairTuple] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [hPRest, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have hDropEq : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * symmetricScale N σ b := funext fun b => (hloc b).2.2.1
  have hMomentScale : mean2 (fun b => (r : ℝ) * symmetricScale N σ b) = r * mean2 (symmetricScale N σ) :=
    hM.linear2.smul (r : ℝ) _ hScaleProp
  have hde := (hDegProd.drop_eq _ _ _ hμ.1 hP).2
  rw [hDropEq] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J hJSub a ha
  have hMuAux5 := hDegProd.sub _ _ J hμ.1 hJSub
  have hDropJ := hDegProd.drop_eq _ _ J hMuAux5 (hDegProd.sub _ _ J hP hJSub)
  have hfb := finrank_both hT.ind hDegreeA
  have hBoundScaled : ∀ b, ((finrank Ω J : ℝ) - r) * symmetricScale N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, hLocAux, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-symmetricScale N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : size2 c = symmetricScale N σ b := by simp only [size2, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * pairTensorNorm N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).comparison10 (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (pairTensorNorm N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) hLocAux hJSub hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * symmetricScale N σ b =
        r * symmetricScale N σ b - ((r : ℝ) + r - finrank Ω J) * symmetricScale N σ b := by ring
    rw [he1]
    exact hds
  have hScaledProp : IsAdmissiblePlaceFunction fun b => ((finrank Ω J : ℝ) - r) * symmetricScale N σ b :=
    IsAdmissiblePlaceFunction.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) hScaleProp hScaleProp
  have hmono := hM.linear2.mono hM.both hScaledProp hDropJ.1 hBoundScaled
  have hMomentEq : mean2 (fun b => ((finrank Ω J : ℝ) - r) * symmetricScale N σ b) =
      ((finrank Ω J : ℝ) - r) * mean2 (symmetricScale N σ) :=
    hM.linear2.smul _ _ hScaleProp
  have hCutApplied := (hCut L Ω t hB (V × V') _ J hMuAux5).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := hJSub hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have hLineP := (hDegProd.line _ _ p hμ.1 (hJSub hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (hDegreeTransfer _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have hDegComp := hDegreeComparison _ hw hw0
      rw [AddEquiv.apply_symm_apply] at hDegComp
      have hLineSnd := (hDegreeData3.line ν' _ p.2 heProp2 hp2 h2).1
      have hm := hM.linear2.mono hM.both hLineP hLineSnd fun b =>
        neg_log_le_of_le (norm_pos_of_mem_of_ne_zero (heProp2.1 b) hp2 h2) le_sup_right
      exact hm.trans (hDegComp.le.trans (ha _ hw hw0))
    · have hLineFst := (valuedInvariant.line ν _ p.1 hT.degreeSub hp1 h1).1
      have hm := hM.linear2.mono hM.both hLineP hLineFst fun b =>
        neg_log_le_of_le (norm_pos_of_mem_of_ne_zero (hT.degreeSub.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [hDropJ.2]

end ArithmeticCore.ValuedFunctionFields.Pair
