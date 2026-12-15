/- Reading edition
Proves that for an involution the character values at identity and at the involution are a
+ b and a − b, with invariant dimension at most a.
-/

module

public import P.Zeta.I.InducedCharacterStatements
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Module

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module LinearMap

theorem involution_character_decomp : involutionCharacterSplit := by
  intro G _ _ V _ _ _ ρ c hc
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ V, T = ρ c := ⟨_, rfl⟩
  have hTInvolutive : ∀ v : V, T (T v) = v := by
    intro v
    have h : ρ (c * c) v = v := by rw [hc, map_one, Module.End.one_apply]
    rwa [map_mul, Module.End.mul_apply, ← hT] at h
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ V, P = (2 : ℂ)⁻¹ • (1 + T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ V, Q = (2 : ℂ)⁻¹ • (1 - T) := ⟨_, rfl⟩
  have hPApply : ∀ v : V, P v = (2 : ℂ)⁻¹ • (v + T v) := by
    intro v; rw [hP]; rfl
  have hQApply : ∀ v : V, Q v = (2 : ℂ)⁻¹ • (v - T v) := by
    intro v; rw [hQ]; rfl
  have hPi : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, hPApply, hPApply, map_smul, map_add, hTInvolutive]
    module
  have hQi : IsIdempotentElem Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, hQApply, hQApply, map_smul, map_sub, hTInvolutive]
    module
  have hsum : (1 : Module.End ℂ V) = P + Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.one_apply, LinearMap.add_apply, hPApply, hQApply]
    module
  have hdiff : T = P - Q := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, hPApply, hQApply]
    module
  have hTraceP : trace ℂ V P = (finrank ℂ (range P) : ℂ) := hPi.isProj_range.trace
  have hTraceQ : trace ℂ V Q = (finrank ℂ (range Q) : ℂ) := hQi.isProj_range.trace
  refine ⟨finrank ℂ (range P), finrank ℂ (range Q), ?_, ?_, ?_⟩
  · rw [Representation.char_one, ← LinearMap.trace_one, hsum, map_add, hTraceP, hTraceQ]
  · change trace ℂ V (ρ c) = _
    rw [← hT, hdiff, map_sub, hTraceP, hTraceQ]
  · refine Submodule.finrank_mono fun v hvInv => ⟨v, ?_⟩
    have hv' : T v = v := by rw [hT]; exact (Representation.mem_invariants ρ v).1 hvInv c
    rw [hPApply, hv']
    module

end ZetaTheory
