/- Reading edition
Derives pairing identities for the last row of a reduced basis matrix from nefness, and
combines them to prove the no-concentration statement.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.N.NoConcentrationAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem norm_dist_estimates (o : AuxiliaryHypotheses) (hN : NefPairingStatement) : ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => ∀ B z G' D',
    IsIntersectionPairing L t x B → IntersectionFormConditions L t B (D' + orthVec) baseVec2 orthVec z → isNef L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    basisExtendsRows ε e → IsDominatingDivisorFamily L Ω G e M → B baseVec2 (M (.last _) - D) = B baseVec2 baseVec2 ∧
      B (eval2 K t) (M (.last _) - D) = B (eval2 K t) baseVec2 ∧ (∀ i : Fin (r + 1),
        B baseVec2 (M i.castSucc - D) = flagDegreeIncrement (Ω := Ω) ν ε i * B (eval2 K t) baseVec2 ∧ B (eval2 K t) (M i.castSucc - D) = 0) ∧
      ∀ a, IsMinimalModuloInitialRows ν P a ε → (∀ b : NormalizedPlace L t, b.1 a = 1 → ∀ V, IsUnitBounded b.1 V → RepresentsDivisorValuation orthVec V 1) →
        B baseVec2 baseVec2 - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, projectiveIndex, hSpecK, hT, hB, hG⟩ : GaloisBasis ∧ ProjectiveLineToolkit ∧ LocalDivisorGeneratorLaws ∧ SuccessiveMinimaSplit ∧ HeightPairingLowerBound ∧ TriangularGadgetBounds :=
    ⟨o.k, o.projectiveIndex, o.gen, o.transversal, o.genBound, o.localData15⟩
  have := hK.closed
  have hkProp := k.hMoment3 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.degreeSub ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h ε e m M he hm hM
  have hf : isNef L Ω B (eval2 K t) := by
    rw [eval2, localSelection, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.hNonneg61 _
  have top : ∀ N, B N (M (.last _) - D) = B N (baseVec2 - orthVec) := fun N =>
    (projectiveIndex.of_mutually_comparable L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (projectiveIndex.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (hSpecK K V).1 (baseVec2 - orthVec)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, isNef L Ω B N → flagDegreeIncrement (Ω := Ω) ν ε i * B N (eval2 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ flagDegreeIncrement (Ω := Ω) ν ε i * B N (eval2 K t) + B N orthVec := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -size2 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : NormalizedPlace L t => -size2 (b.1 (m b i i)) :=
      funext fun b => by simp [neg_log_inv]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ hkProp.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, hkProp.linear2.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have hBVanish : ∀ i : Fin (r + 1), B (eval2 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.hFiberIsotropic, hn.hFiberOrth] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.hBaseOrth, sub_zero], by rw [top, map_sub, hn.hFiberOrth, sub_zero], fun i => ⟨?_, hBVanish i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.hFormTensor
    rw [hn.hBaseOrth, hI.symm baseVec2 (eval2 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(projectiveIndex.of_mutually_comparable L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, hBVanish, mul_zero]
  have hNSpec := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B baseVec2 baseVec2 + B orthVec orthVec := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.hBaseOrth, hI.symm orthVec baseVec2]
    ring
  have t2 := hn.hOrthD
  have a2 := (two (.last r) _ hNSpec).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (eval2 K t), hBVanish, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.hSelfPairingGe]

theorem no_concentration_proof : SelfIntersectionBoundOfInputs := by
  intro o hPrev hQuadBound hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : SuccessiveMinimaSplit ∧ ExistsGeneralCaseBasis ∧ UniformBoxBoundStatement ∧ TaggedSpanAndBasis := ⟨o.transversal, o.generation3, o.thin, o.flag⟩
  have hS := norm_dist_estimates o hS L Ω K t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.degreeSub ha0
  obtain ⟨hFSpec, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', heOne⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := hPrev L Ω K t x hb hK _ _ G e hFSpec
  obtain ⟨M', hM'⟩ := hPrev L Ω K t x hb hK _ _ G e' hFSpec
  obtain ⟨p1, p2, hBoundEps, hFourSmulMem⟩ := hS ε e M hε he hM
  obtain ⟨hBoundedDefinable, hScalarsFormula, hEvalAdNeg, -⟩ := hS 1 e' M' (by simp) heOne hM'
  have s1 := (hT L Ω t hb _ ν h.degreeSub ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.degreeSub 1 (by simp)).2.1
  set δ := avgLogCovolume ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : isNef L Ω B (eval2 K t) := nonneg_pairing_levelSet hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have riemannRochSpace2 := hn.riemannRochSpace2
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, hqLower, hqUpper⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have hqPos : (0 : ℝ) < q := hδ.trans_lt hqLower
  have ev : ∀ N, B (baseVec2 + q • eval2 K t) N = B baseVec2 N + q * B (eval2 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (baseVec2 + q • eval2 K t) (baseVec2 + q • eval2 K t) = B baseVec2 baseVec2 + 2 * q * B (eval2 K t) baseVec2 := by
    rw [ev, hI.symm baseVec2, hI.symm (eval2 K t) (_ + _), ev, ev, hn.hFiberIsotropic, hI.symm baseVec2 (eval2 K t)]
    ring
  have Hc : B (baseVec2 + q • eval2 K t) (∑ i, (M i - D)) = B baseVec2 baseVec2 + (q + δ) * B (eval2 K t) baseVec2 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (hBoundEps i).1, (hBoundEps i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B baseVec2 baseVec2 + 2 * q * B (eval2 K t) baseVec2 := by positivity
  have key := hQuadBound L Ω K t x hb hK B hI _ _ G e e' M M' D (baseVec2 + q • eval2 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D baseVec2 orthVec h)
  · rw [HH, Hc] at key
    have hSqLe : (B baseVec2 baseVec2 + (q + δ) * B (eval2 K t) baseVec2) ^ 2 ≤ (B baseVec2 baseVec2 + 2 * q * B (eval2 K t) baseVec2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hResidueMem := hFourSmulMem a hg ha
    have hSumLe : 3 * ∑ i, B (M i - D) (M i - D) ≤ B baseVec2 baseVec2 + 2 * q * B (eval2 K t) baseVec2 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have hMulLt := mul_lt_mul_of_pos_right hqUpper fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at hMulLt
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hBoundedDefinable, hScalarsFormula]
      positivity
    · rw [(hEvalAdNeg i).1, (hEvalAdNeg i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.hFormTensor N hN') (mul_nonneg hqPos.le (hf N hN'))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
