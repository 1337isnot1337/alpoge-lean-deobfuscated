/- Reading edition
Shows every unit of the completed tensor algebra factors as a global unit times an element
of a deep filtration level, using density of the field in its completion and a valuation
threshold.
-/

import Mathlib
import P.Analytic.G.GeometricSeriesInverseInLocalFiltration
import P.Analytic.L.LocalConjugateFiltrationMultiplicativity

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem exists_le_valuationThreshold (γ : WithZero (Multiplicative ℤ)) : ∃ n : ℤ, γ ≤ valuationThreshold (-n) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨Multiplicative.toAdd g, le_of_eq ?_⟩
    simp [valuationThreshold]

private theorem valuationThreshold_antitone (a b : ℤ) (h : a ≤ b) : valuationThreshold (-a) ≤ valuationThreshold (-b) := by
  unfold valuationThreshold
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))

private theorem exists_approximation_in_adic_completion (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K)
    (k : ℤ) : ∃ a : K, Valued.v (y - algebraMap K (v.adicCompletion K) a) ≤ valuationThreshold k := by
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v (valuationThreshold k)
  have hValBNeZero : Valued.v b ≠ 0 := by
    rw [hb]; exact WithZero.coe_ne_zero
  have hr : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict b ≠ 0 :=
    ((Valuation.restrict_pos_iff _ b).mpr (zero_lt_iff.mpr hValBNeZero)).ne'
  have hS : {z : v.adicCompletion K | Valued.v (z - y) < Valued.v b} ∈ nhds y := by
    rw [Valued.mem_nhds]
    exact ⟨Units.mk0 _ hr, fun z hz => (Valuation.restrict_lt_iff _).mp hz⟩
  obtain ⟨a, ha⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v)).mem_nhds hS
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) a - y) < Valued.v b := ha
  rw [Valuation.map_sub_swap, ← hb]
  exact ha'.le

theorem localUnit_eq_global_mul_deep (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)ˣ) :
    ∃ y : Mˣ, ∃ w ∈ latticeUnitSubgroup K M v α j,
      (x : (v.adicCompletion K ⊗[K] M)) = (1 ⊗ₜ[K] (y : M)) * (w : (v.adicCompletion K ⊗[K] M)) := by
  classical
  obtain ⟨B, hB, hBSpec⟩ := exists_normal_basis_filtration (K := K) (M := M) (v := v) α hα
  choose n hn using fun τ => exists_le_valuationThreshold
    (Valued.v (B.repr ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) τ))
  obtain ⟨N, hN⟩ := Finite.exists_le n
  have hInvMem : ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) ∈
      galoisOrbitLattice K M v α (-N) :=
    (hBSpec _ _).2 fun τ => (hn τ).trans (valuationThreshold_antitone _ _ (hN τ))
  choose a ha using fun τ => exists_approximation_in_adic_completion v (B.repr (x : v.adicCompletion K ⊗[K] M) τ) (j + N + c)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : M, y₀ = ∑ τ, a τ • τ α := ⟨_, rfl⟩
  have hx : (x : v.adicCompletion K ⊗[K] M) =
      ∑ τ, B.repr (x : v.adicCompletion K ⊗[K] M) τ ⊗ₜ[K] τ α := by
    conv_lhs => rw [← B.sum_repr (x : v.adicCompletion K ⊗[K] M)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hy : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ =
      ∑ τ, algebraMap K (v.adicCompletion K) (a τ) ⊗ₜ[K] τ α := by
    rw [hy₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hδ : (x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀ ∈ galoisOrbitLattice K M v α (j + N + c) := by
    rw [hy]
    nth_rewrite 1 [hx]
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    rw [← TensorProduct.sub_tmul]
    exact AddSubgroup.subset_closure ⟨_, τ, ha τ, rfl⟩
  have hm := hmul _ _ _ _ hInvMem hδ
  have hidx : -N + (j + N + c) - (c : ℤ) = j := by ring
  rw [hidx] at hm
  obtain ⟨w', hw'⟩ : ∃ w' : v.adicCompletion K ⊗[K] M, w' = 1 +
      -(((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) *
        ((x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀)) := ⟨_, rfl⟩
  have hu : IsUnit w' := by
    rw [hw']
    exact isUnit_one_add_of_mem α hα c hmul j hj _ (neg_mem hm)
  have hxw : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ = (x : v.adicCompletion K ⊗[K] M) * w' := by
    rw [hw', mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    abel
  have hy0 : y₀ ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.tmul_zero] at hxw
    have hZeroUnit : IsUnit (0 : v.adicCompletion K ⊗[K] M) := hxw ▸ (x.isUnit.mul hu)
    have hZeroEqOne : (0 : v.adicCompletion K ⊗[K] M) = 1 := isUnit_zero_iff.mp hZeroUnit
    apply B.ne_zero (1 : Gal(M/K))
    rw [← mul_one (B 1), ← hZeroEqOne, mul_zero]
  refine ⟨Units.mk0 y₀ hy0, hu.unit⁻¹, ?_, ?_⟩
  · refine inv_mem (Subgroup.subset_closure ?_)
    show ((hu.unit : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) - 1 ∈ galoisOrbitLattice K M v α j
    rw [IsUnit.unit_spec, hw', add_sub_cancel_left]
    exact neg_mem hm
  · rw [Units.val_mk0, hxw]
    exact (Units.mul_inv_cancel_right (x : v.adicCompletion K ⊗[K] M) hu.unit).symm

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
