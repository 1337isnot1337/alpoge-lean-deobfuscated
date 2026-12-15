/- Reading edition
Derives the bounded model statement from a differential model by choosing a transcendental
t and nonzero s with s and t·s regular differential coefficients, using genus at least
two.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField

namespace BoundedModelOfDifferentialModel

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem transcendental_div_of_linear_independent (hCurve9 : IsCurveFunctionField k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := hCurve9.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem exists_transcendental_regular_pair (hsmooth : RegularDualBasisExistence) (hBasisProps3 : DifferentialBasisProperties) (hCurve9 : IsCurveFunctionField k K)
    (hg : 2 ≤ genus2 k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ IsRegularDifferentialCoeff k t s ∧ IsRegularDifferentialCoeff k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := hCurve9.1
  obtain ⟨𝓑, hBasis10, hDualReg⟩ := hsmooth k K hCurve9 t₀ ht₀
  obtain ⟨hli, -, -, hcard, hSpanAux⟩ := hBasisProps3 k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard hDualReg]; omega)
  have hPairIndep : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := hPairIndep.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have htTrans : Transcendental k t := transcendental_div_of_linear_independent hCurve9 hPairIndep
  obtain ⟨𝓒, hSmooth12, hCDef5⟩ := hsmooth k K hCurve9 t htTrans
  obtain ⟨-, -, -, -, hbij⟩ := hBasisProps3 k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [hSmooth12] at hs
  refine ⟨t, s, htTrans, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (hSpanAux.1 ?_)
    simp only [hBasis10, ← hs, zero_smul]
  · unfold IsRegularDifferentialCoeff; rw [hs, ← hBasis10]; exact hDualReg a
  · unfold IsRegularDifferentialCoeff
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← hBasis10]
    exact hDualReg b

end BoundedModelOfDifferentialModel

open BoundedModelOfDifferentialModel in
theorem bounded_model_of_differential_model : BoundedModelOfDifferentialModel := by
  intro hsmooth hBasisProps3 n hHomog10 k K _ _ _ _ hCurve9 hg
  obtain ⟨t, s, htTrans, hs, hreg, hRegSpec⟩ := exists_transcendental_regular_pair hsmooth hBasisProps3 hCurve9 hg
  obtain ⟨𝓑, hBasis10, hDualReg⟩ := hsmooth k K hCurve9 t htTrans
  obtain ⟨hli, -, -, hcard, -⟩ := hBasisProps3 k K 𝓑
  let e : Fin (genus2 k K) ≃ 𝓑.Index2 := (Fintype.equivFinOfCardEq (hcard hDualReg).symm).symm
  obtain ⟨_, G, -, hGMonic, hGRel, -⟩ := hHomog10 k K hCurve9 t s htTrans hs hreg hRegSpec (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => hBasis10 ▸ hDualReg (e a))
  exact ⟨G, t, _, hGMonic, hGRel⟩

end ArithmeticResults.Curves2
