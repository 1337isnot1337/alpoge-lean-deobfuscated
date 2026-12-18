/- Reading edition
Establishes monotonicity of regular form bounds, compares archimedean squared norms under
field maps and specifies divisibility and growth conditions for auxiliary even integers.
Warning: `hundred_le_lam` is an Ackermann bound comparison with no hundred and no lambda. `HasEffectiveThetaLevels` packages auxiliary even integers; no Frobenius appears. `hStepAux5` is the hypothesis that the dimension is nonzero.
-/

import P.Heights.C.CanonicalHeightReductionStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Neron2
open scoped ENNReal NNReal Classical

namespace TopFormTransfer
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F] {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ}
theorem mono {m : ImportedTopFormModel L K g} {H H' : ℝ} (l : H ≤ H') (h : formIdealHeightBound m H) : formIdealHeightBound m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem coe_coeff_ne_zero (m : ImportedTopFormModel L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem mapped_coords_and_arch_sq_norm (al : ModelNormCompat) (hCompositumDescent : CompositumDescent) (h : IsScalarExtensionCompositum a ψ) (m : ImportedTopFormModel L K g) : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (fun j => ψ (m.coord j)) ∧
    ∀ σ : AlgebraicNumbers3 →+* ℂ, archimedeanFormNorm σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.archSqNorm2 (σ.comp a) :=
  have p := (al L K g).1 m
  have q := hCompositumDescent L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (coe_coeff_ne_zero m) σ).trans (p.2 _)⟩
theorem hundred_le_lam {g C : ℕ} (hStepAux5 : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hStepAux5
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def HasEffectiveThetaLevels : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (thetaModelHeightBound M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end TopFormTransfer
end CanonicalHeights2.P
