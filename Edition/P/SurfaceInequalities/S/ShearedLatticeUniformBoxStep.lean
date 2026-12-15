/- Reading edition
Defines a valuation-ring submodule of sheared coordinate tuples, checks closure under
addition and scaling, and proves the uniform box bound step by rescaling spans with an
inverse unit.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

namespace UniformBoxBoundStatement

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem isIntegral_of_mem_all_valuationSubrings2 (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
    IsIntegral Ω f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap Ω K) ⊆ V.toSubring},
      V.1.toSubring) := Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have e : Subring.closure (Set.range (algebraMap Ω K)) = (algebraMap Ω K).range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap Ω K))) f := hmem
  rw [e] at hI
  let φ : Ω ≃+* (algebraMap Ω K).range := RingEquiv.ofBijective (algebraMap Ω K).rangeRestrict
    ⟨fun a b hab => (algebraMap Ω K).injective (congrArg Subtype.val hab),
      (algebraMap Ω K).rangeRestrict_surjective⟩
  exact (RingEquiv.isIntegral_iff φ (by ext a; rfl) f).2 hI

theorem inv_smul_mem_span_of_smul_mem {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
    {ι : Type} (g : ι → W) (S : Set ι) {y : W} (hy : y ∈ Submodule.span V ((fun f => u • g f) '' S)) :
    u⁻¹ • y ∈ Submodule.span V (g '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [inv_smul_smul₀ hu]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a hz

def shearedLatticeSubmodule {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (SubFamily K ρ) where
  carrier := {z | z.2 / σ ∈ V ∧ ∀ j, (z.1 j - z.2 / σ * w' j) / u ∈ V}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa [add_div] using add_mem ha hb, fun j => ?_⟩
    have : ((a + b).1 j - (a + b).2 / σ * w' j) / u =
        (a.1 j - a.2 / σ * w' j) / u + (b.1 j - b.2 / σ * w' j) / u := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    rw [this]; exact add_mem (ha' j) (hb' j)
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, fun j => ?_⟩
    · have : (c • z).2 / σ = (c : K) * (z.2 / σ) := by
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h2, mul_div_assoc]
      rw [this]; exact mul_mem c.2 hz
    · have : ((c • z).1 j - (c • z).2 / σ * w' j) / u = (c : K) * ((z.1 j - z.2 / σ * w' j) / u) := by
        have h1 : (c • z).1 j = (c : K) * z.1 j := rfl
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h1, h2]; ring
      rw [this]; exact mul_mem c.2 (hz' j)

end UniformBoxBoundStatement

open UniformBoxBoundStatement in
theorem uniform_box_step_proof : UniformBoxStep := by
  intro hSlopeInput hIgnore hGlConj nb L Ω K _ _ _ _ _ t x hL hOmegaPos A A' hD r κ ν P G D tensorPad formulaElem hS
  have := hOmegaPos.closed
  intro w hw m hm s hs H
  by_cases hρ : contractPair κ w = 0
  ·
    have hW2Zero : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) hW2Zero)
    obtain ⟨b, hb⟩ := exists_of_cofinite hSlopeInput hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V hVal
      have hH : IsUnitBounded b.1 V := fun a _ => hVal a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (over_of_gradeExposed hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', hShape⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := hGlConj K V
      have hu0 := (hgen D u hu).1
      have hGenD := (hgen D u' hu').1
      have hGenTheta := (hgen tensorPad θ hθ).1
      have hGenX := (hgen (-formulaElem) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen formulaElem 1 (hb V hH)).2.1
        simpa using ((hgen (-formulaElem) _ h).2.2.1 x').1 hx'
      have hInvMem : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero hGenD hGenTheta) hGenX
      have hle : unitSubmodule G V ≤ shearedLatticeSubmodule V u' (u' * θ * x') w' := by
        unfold unitSubmodule
        rw [hShape, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, hGenD] using hVal (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (hVal _) hInvMem
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [hW2Zero]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← valuation_le_iff_div_mem5 V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have hIntegralA := isIntegral_of_mem_all_valuationSubrings2 (Ω := Ω) _ fun V hV => (key V hV).1
    have hIntegralB := isIntegral_of_mem_all_valuationSubrings2 (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact hOmegaPos.trans (this ▸ (hIntegralB.mul hIntegralA.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL hOmegaPos A A' hD Ψ (contractPair κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((hGlConj K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have hSpanMem : ∀ z ∈ unitSubmodule G V, contractPair κ z ∈ Submodule.span V ((fun f => u • logDerivativePair A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : contractPair κ (0 : SubFamily K (r + 1)) = 0 := by rw [← rhoLinear_apply, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← rhoLinear_apply, map_add, rhoLinear_apply, rhoLinear_apply]; exact add_mem ha hb
      | smul a z _ hz =>
        have : contractPair κ (a • z) = (a : K) • contractPair κ z := by
          rw [← rhoLinear_apply, ← rhoLinear_apply]; exact (rhoLinear2 κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := inv_smul_mem_span_of_smul_mem hu0 (logDerivativePair A A') (Ψ : Set K) (hSpanMem _ hwl)
    have e : u⁻¹ • contractPair κ ((u / c) • w) = c⁻¹ • contractPair κ w := by
      rw [← rhoLinear_apply, map_smul, rhoLinear_apply, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
