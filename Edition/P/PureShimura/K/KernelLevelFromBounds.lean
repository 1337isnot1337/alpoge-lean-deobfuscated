/- Reading edition
Combines product estimates and theta bounds supplied as hypotheses to prove the kernel
level statement for a given scheme datum.
-/

import Mathlib
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements

set_option autoImplicit false

namespace PureShimura2.BinaryPolynomial2

theorem kernel_level_from_product_theta (S : Scheme2) : kernelLevelFromProductAndThetaBounds S := by
  intro hDecomposition hE hC hA D U₀ hBaseSpec
  obtain ⟨sum_complement_exponents_eq, hcs⟩ := hDecomposition D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ hBaseSpec
  obtain ⟨auxCost, hca⟩ := hA D U₀ hBaseSpec
  refine ⟨cc + ce + auxCost, fun y hy k η hBounds hEtaSpec => ?_⟩
  obtain ⟨⟨𝔢, U, hDecomp⟩, -, -, hDecompConclusion⟩ := hcs y hBounds.1
  obtain ⟨N, hN, hNLe⟩ := hcc y hy k η hBounds hEtaSpec
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 hBounds hEtaSpec hDecomp.1
  obtain ⟨N'', hAuxNSpec, hAuxNLe⟩ := hca y hy k η hBounds hEtaSpec U 𝔢 hDecomp
  refine ⟨N * N' * N'', (hDecompConclusion 𝔢 U hDecomp).2.2 N N' N'' hN hN' hAuxNSpec, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := hEtaSpec.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul hNLe hN'le (by positivity) (pow_nonneg hX _)) hAuxNLe (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end PureShimura2.BinaryPolynomial2
