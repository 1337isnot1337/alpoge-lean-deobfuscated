/- Reading edition
Combines local ring existence, a full pair witness, parameter-count base-change invariance
and several auxiliary hypotheses to prove the final model-level bound, starting from an
explicit witness pair with its index.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem assemble_main_bound_of_pair_witness : ZeroDegreeNodeStep := by
  intro K hCAux hBezout hD hSum hH hkSqMul hEBound L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS ⟨β₀, n0, h0⟩
  have deg := K.degree L Ω F t hB X b S M hM.pre
  obtain ⟨E, S₁, M₁, e, new, hE, hq, h₁, R, hj⟩ := hH L Ω F t hB X b S M hM.pre (· = 0)
  obtain ⟨S₂, M₂, e', h₂, p1, p2, -⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ (hEBound L Ω F S S₁ M M₁ e E new hE R hS hq)
  refine ⟨S₂, M₂, h₂, ?_, fun j ha h i' => ?_⟩
  · have h1 := hkSqMul L S E (hCAux L Ω F t hB hg X b S M hM) hS (by omega) hE
      (((hq β₀ n0).mpr h0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩) fun β hβ => (hq β (hE β hβ).1).mp (.inl hβ)
    have h2 := (hBezout L Ω F S S₁ M M₁ e E new hE R).2.1
    rw [Set.ncard_image_of_injective _ e.ι.injective] at p2
    omega
  · obtain ⟨π, ρ, h1, h2⟩ := hSum L Ω F t hB X b S M hM.pre j ha h
    obtain ⟨i₁, hi₁⟩ := hj j ha h (e'.ι i')
    obtain ⟨k, rfl⟩ := (p1 i₁).mp (by
      rintro ⟨_, ⟨γ, rfl, hγ⟩, rfl⟩
      obtain ⟨β, rfl⟩ := ρ.surjective γ
      have n1 : ρ β ∈ S.nodeSupport2 := hγ.elim (fun h => (hE _ h).1) fun h => S.swap_mem_branches_iff.mp (hE _ h).1
      have hBetaMem : β ∈ S.nodeSupport2 := S.mem_int_image_iff.mpr fun h => S.mem_int_image_iff.mp n1 (by rw [← (h2 β).2.1, h])
      have q := (hq _ n1).mp hγ
      rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1] at q
      refine (p1 _).mpr ⟨i', rfl⟩ ⟨_, ⟨β, rfl, (hq β hBetaMem).mpr q⟩, h₁.inj (Valuation.ext fun f => ?_)⟩
      rw [← hi₁, e.v, e.v, (h2 β).1, (h1 _).2])
    exact ⟨k, fun f => by rw [← e'.v, ← e'.v, hi₁]⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
