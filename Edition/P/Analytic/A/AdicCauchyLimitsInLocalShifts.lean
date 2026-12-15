/- Reading edition
Proves that sequences with successive differences in shrinking adic valuation levels
converge, both in the completion and in the tensor product with a normal-basis extension.
-/

import Mathlib
import P.Analytic.L.LocalNormalBasisFiltration
import P.Analytic.A.AdicCompletionCauchyLimit

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem adic_cauchy_converges (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ valuationThreshold (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ valuationThreshold (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with hPermDef
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have hPiNe : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValPow : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := exists_limit_with_valuation_bound v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, hValPow]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * valuationThreshold (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [valuationThreshold, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hPiNe]
    simp
  rw [hsplit, map_mul, hValPow]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = valuationThreshold (j + r) := by
      rw [valuationThreshold, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring

theorem shift_cauchy_converges (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ galoisOrbitLattice K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ galoisOrbitLattice K M v α (j + r) := by
  obtain ⟨B, -, hB⟩ := exists_normal_basis_filtration (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ valuationThreshold (j + r) := by
    intro τ r
    have h := (hB _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    adic_cauchy_converges v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (hB _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
