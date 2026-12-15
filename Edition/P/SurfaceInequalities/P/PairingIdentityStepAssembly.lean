/- Reading edition
Proves the pairing identity step by combining generic base change, successive minima
splitting, and tagged slot data for an admissible intersection pairing.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem pairing_identity_step_proof : PairingIdentityStep := by
  intro k hIgnore hGlConj hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h B z hI hn ε e M hε he hM
  have := hK.closed
  have hkProp := k.hMoment3 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.degreeSub ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h ε e m M he hm hM
  have hf : isNef L Ω B (eval2 K t) := by
    rw [eval2, localSelection, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.hNonneg61 _
  have top : ∀ N, B N (M (.last _) - D) = B N (paddedTensor - hIsFormula) := fun N =>
    (hIgnore.of_mutually_comparable L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (hIgnore.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (hGlConj K V).1 (paddedTensor - hIsFormula)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, isNef L Ω B N → flagDegreeIncrement (Ω := Ω) ν ε i * B N (eval2 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ flagDegreeIncrement (Ω := Ω) ν ε i * B N (eval2 K t) + B N hIsFormula := fun i N hN => by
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
    rw [hn.hBaseOrth, hI.symm paddedTensor (eval2 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(hIgnore.of_mutually_comparable L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, hBVanish, mul_zero]
  obtain ⟨n1, hn1Spec⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B paddedTensor paddedTensor + B hIsFormula hIsFormula := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.hBaseOrth, hI.symm hIsFormula paddedTensor]
    ring
  have t2 : B (M (.last _)) hIsFormula = -B hIsFormula hIsFormula := by
    have := top hIsFormula
    rw [map_sub, map_sub, hI.symm hIsFormula D, hI.symm hIsFormula paddedTensor, hn.hOrthD, hn.hBaseOrth, hI.symm hIsFormula (M _)] at this
    linarith
  have a2 := (two (.last r) _ hn1Spec).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.hFormD2).2
  have a3 := hBVanish (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.hOrthD, ← sub_eq_zero.1 a3] at a0
  linarith [hn.hSelfPairingGe]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
