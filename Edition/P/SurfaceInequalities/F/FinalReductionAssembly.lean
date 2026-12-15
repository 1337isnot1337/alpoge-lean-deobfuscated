/- Reading edition
Combines local point data, derivation invariance, modular action invariance and further
reductions to prove the final reduction statement.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem final_reduction_proof : GrowthApproximationOfInputs := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have hFactor := k.hMoment3 hb
  obtain ⟨a, ha0, ha⟩ := hFactor.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => if size2 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    hFactor.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (hFactor.product a ha0).1 hφ
  set χ : NormalizedPlace L t → ℝ := fun b => if size2 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ mean2 χ := hFactor.linear2.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (mean2 χ + 1) := by positivity
  have hs : IsAdmissiblePlaceFunction ((ε / (mean2 χ + 1)) • χ) := hFactor.map₂ (fun u _ => (ε / (mean2 χ + 1)) * u) _ _ (by simp) hi hi
  have hy : IsAdmissiblePlaceFunction (φ + (ε / (mean2 χ + 1)) • χ) := hFactor.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (mean2 χ + 1)) • χ with hyStep
  have good : ∀ b : NormalizedPlace L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, Good L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [hyStep, hχ, h0, h, neg_log_one] using hc)
  have all : ∀ b : NormalizedPlace L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, Good L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : size2 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((negLog_le_iff one_ne_zero h0).1 (by rw [neg_log_one, e]))
        ((negLog_le_iff h0 one_ne_zero).1 (by rw [neg_log_one, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [hyStep, hχ, h', localDropBound] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := hFactor.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [hyStep, hFactor.linear2.add _ _ hφ hs, hFactor.linear2.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := hFactor.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.IsPullbackBy (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', hMuSpec, hMuBound, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', hMuSpec, e ▸ p2 z _ h2, hMuBound⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
