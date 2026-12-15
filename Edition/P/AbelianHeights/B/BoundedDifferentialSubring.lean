/- Reading edition
Defines differentials spanned by generator derivatives with bounded coefficients, builds
the subring of bounded elements with bounded differentials, and proves membership criteria
for embedded function field elements.
-/

module
public import P.AbelianHeights.T.TranscendenceBasesOfCompositum
public import P.AbelianHeights.G.GaussValuationResidueIndependence

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace BoundedDifferentials

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def InIntegralDifferentialSpan (ω : Ω[Ω⁄AlgebraicNumbers3]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D AlgebraicNumbers3 Ω (U i)

variable {w U}

theorem zero_mem_integral_differential_span : InIntegralDifferentialSpan w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem InIntegralDifferentialSpan.add {ω ω' : Ω[Ω⁄AlgebraicNumbers3]} (h : InIntegralDifferentialSpan w U ω) (h' : InIntegralDifferentialSpan w U ω') : InIntegralDifferentialSpan w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem InIntegralDifferentialSpan.smul {ω : Ω[Ω⁄AlgebraicNumbers3]} (h : InIntegralDifferentialSpan w U ω) {c : Ω} (hc : w c ≤ 1) : InIntegralDifferentialSpan w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem InIntegralDifferentialSpan.neg2 {ω : Ω[Ω⁄AlgebraicNumbers3]} (h : InIntegralDifferentialSpan w U ω) : InIntegralDifferentialSpan w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem sum_mem_integral_differential_span {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄AlgebraicNumbers3]} (h : ∀ i ∈ s, InIntegralDifferentialSpan w U (ω i)) :
    InIntegralDifferentialSpan w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_integral_differential_span
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem weightedSpanBound_D_generator (i : Fin n) : InIntegralDifferentialSpan w U (D AlgebraicNumbers3 Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def differentialSubring : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ InIntegralDifferentialSpan w U (D AlgebraicNumbers3 Ω f)}
  zero_mem' := ⟨by simp, by simpa using zero_mem_integral_differential_span⟩
  one_mem' := ⟨by simp, by simpa using zero_mem_integral_differential_span⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.neg2⟩

theorem mem_of_mul_mem_of_valuation_eq_one {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ differentialSubring w U) (hb1 : w b = 1)
    (hfb : f * b ∈ differentialSubring w U) : f ∈ differentialSubring w U := by
  refine ⟨hf, ?_⟩
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D AlgebraicNumbers3 Ω f = b⁻¹ • (D AlgebraicNumbers3 Ω (f * b) - f • D AlgebraicNumbers3 Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hBNeZero, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).neg2).smul (by rw [map_inv₀, hb1, inv_one])

theorem map_mem_differential_subring_of_frame {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} (a : F →ₐ[AlgebraicNumbers3] Ω) {T : Fin g → F}
    (hT : IsBoundedDifferentialFrame (segmentPoint w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ differentialSubring w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower AlgebraicNumbers3 F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have hMapEq := congrArg (KaehlerDifferential.map AlgebraicNumbers3 AlgebraicNumbers3 F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at hMapEq
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at hMapEq
  rw [hMapEq]
  refine sum_mem_integral_differential_span _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (weightedSpanBound_D_generator (e i)).smul (hc i)

theorem of_differential_span_hypotheses (hA : AppendIndependentCompositum) (hB : SharpFrameGaussRestriction) : BoundedDifferentialsStep := by
  intro facts _ hFactsAux _ hAuxData
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' hHeightBound hKey hT hT'
  constructor
  · intro hInput
    have hAuxResult := (hAuxData F E Ω a b s w hw g hHeightBound ⟨T, hT⟩ hInput).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ differentialSubring w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact map_mem_differential_subring_of_frame a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact map_mem_differential_subring_of_frame b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' hHeightBound hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, hfa, hfb⟩ := hAuxResult f (Set.mem_univ f) hf
      exact (mem_of_mul_mem_of_valuation_eq_one hf (hsub hβ) hfa (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.dual_core_upgrade Ω s w (g + g') _ hKey hframe
    exact hFactsAux F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end BoundedDifferentials

public theorem bounded_differentials_hold : BoundedDifferentialsStep := BoundedDifferentials.of_differential_span_hypotheses BoundedDifferentials.append_algIndep_of_compositum gauss_left_of_append

end ArithmeticCore.AbelianHeights2.Semistable2
