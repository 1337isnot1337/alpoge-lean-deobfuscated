/- Reading edition
Combines a constant versus linear perturbation estimate with the inequality 6g+6 ≤ G′(g)
to verify the perturbation family hypothesis for every growth function obtained by a
forward step.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.W.WittPerturbationFamilyBound
import P.ExplicitBounds.F.FilteredWittFixedPointIteration

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta

private theorem six_mul_add_six_le_forward {a : ℕ} {G G' : ℕ → ℕ} (hG : ForwardStep a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hGLower⟩, hGSpec⟩ := hG
  have hCubeLeG : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hGLower b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (hCubeLeG b)
  have hIterateOneLeNine : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have hSixMulAddLeCube : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := hSixMulAddLeCube
    _ ≤ G g := hCubeLeG g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hIterateOneLeNine
    _ ≤ G' g := hGSpec g

theorem ForwardStepInputs.perturbation_family : holdsAfterForwardStep EffectiveChain.wittPerturbationFamily := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨WittPerturbations.coordinateDegreeBound 𝓜,
    (EffectiveChain.perturbation_constant_le_linear hB).trans (six_mul_add_six_le_forward hG g),
    EffectiveChain.perturbation_family_exists WittPerturbations.filtered_witt_approximate_fixed_point 𝓜 I hH hC⟩

end ArithBounds.ProjectiveEstimates.OrderedLevels
