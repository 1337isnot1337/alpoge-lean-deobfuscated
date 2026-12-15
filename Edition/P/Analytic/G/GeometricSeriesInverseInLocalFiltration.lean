/- Reading edition
Assuming the conjugate filtration is multiplicative up to shift c, shows 1 + x is a unit
with inverse in the same level for x of level above c, via a geometric series.
-/

import Mathlib
import P.Analytic.L.LocalNormalBasisFiltration
import P.Analytic.A.AdicCauchyLimitsInLocalShifts

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma neg_pow_succ_mem_localShiftPoint (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ galoisOrbitLattice K M v α j) :
    ∀ n : ℕ, (-x) ^ (n + 1) ∈ galoisOrbitLattice K M v α (j + n) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 := hmul _ _ _ _ ih ((galoisOrbitLattice K M v α j).neg_mem hx)
    rw [pow_succ]
    refine localShiftPoint_antitone (K := K) (M := M) (v := v) α ?_ h1
    push_cast
    omega

private lemma exists_inverse_one_add_mem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ galoisOrbitLattice K M v α j) :
    ∃ s : (v.adicCompletion K ⊗[K] M), (1 + x) * s = 1 ∧ s - 1 ∈ galoisOrbitLattice K M v α j := by
  have hp := neg_pow_succ_mem_localShiftPoint α c hmul j hj x hx
  have hdiff : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1 + 1), (-x) ^ i) -
      (∑ i ∈ Finset.range (r + 1), (-x) ^ i) ∈ galoisOrbitLattice K M v α (j + r) := by
    intro r
    rw [Finset.sum_range_succ _ (r + 1)]
    simpa using hp r
  obtain ⟨s, hs⟩ := shift_cauchy_converges α hα j (fun r => ∑ i ∈ Finset.range (r + 1), (-x) ^ i) hdiff
  refine ⟨s, ?_, ?_⟩
  · have key : ∀ r : ℕ, (1 + x) * s - 1 ∈ galoisOrbitLattice K M v α (j + r) := by
      intro r
      have hsr := hs r
      have hNegGeomSum := mul_neg_geom_sum (-x) (r + 1)
      rw [sub_neg_eq_add] at hNegGeomSum
      have hsplit : (1 + x) * s - 1 =
          ((s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            x * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i)) + -((-x) ^ (r + 1)) := by
        have e : (1 + x) * s - 1 = (1 + x) * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            ((1 + x) * ∑ i ∈ Finset.range (r + 1), (-x) ^ i - 1) := by ring
        rw [e, hNegGeomSum]
        ring
      rw [hsplit]
      refine add_mem (add_mem hsr ?_) ((galoisOrbitLattice K M v α (j + r)).neg_mem (hp r))
      have h2 := hmul _ _ _ _ hx hsr
      refine localShiftPoint_antitone (K := K) (M := M) (v := v) α ?_ h2
      omega
    have h0 : (1 + x) * s - 1 = 0 := by
      refine eq_zero_of_mem_all_localShiftPoint α hα _ ?_
      intro k
      refine localShiftPoint_antitone (K := K) (M := M) (v := v) α ?_ (key (k - j).toNat)
      omega
    exact sub_eq_zero.mp h0
  · simpa using hs 0

theorem mem_periodGraphPlane_iff_sub_one_mem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (u : (v.adicCompletion K ⊗[K] M)ˣ) :
    u ∈ latticeUnitSubgroup K M v α j ↔ (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j := by
  let H : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
    { carrier := {u | (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j}
      mul_mem' := by
        intro a b ha hb
        change ((a : (v.adicCompletion K ⊗[K] M)) - 1) ∈ galoisOrbitLattice K M v α j at ha
        change ((b : (v.adicCompletion K ⊗[K] M)) - 1) ∈ galoisOrbitLattice K M v α j at hb
        change (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          galoisOrbitLattice K M v α j
        have h := hmul _ _ _ _ ha hb
        have e : (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) =
            ((a : (v.adicCompletion K ⊗[K] M)) - 1) * ((b : (v.adicCompletion K ⊗[K] M)) - 1) +
              ((a : (v.adicCompletion K ⊗[K] M)) - 1) + ((b : (v.adicCompletion K ⊗[K] M)) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine add_mem (add_mem (localShiftPoint_antitone (K := K) (M := M) (v := v) α ?_ h) ha) hb
        omega
      one_mem' := by
        change (((1 : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          galoisOrbitLattice K M v α j
        simp
      inv_mem' := by
        intro w hw
        change ((w : (v.adicCompletion K ⊗[K] M)) - 1) ∈ galoisOrbitLattice K M v α j at hw
        change (((w⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          galoisOrbitLattice K M v α j
        obtain ⟨s, hs, hs1⟩ := exists_inverse_one_add_mem α hα c hmul j hj _ hw
        have hWMulSEqOne : (w : (v.adicCompletion K ⊗[K] M)) * s = 1 := by simpa using hs
        rw [Units.inv_eq_of_mul_eq_one_right hWMulSEqOne]
        exact hs1 }
  constructor
  · intro h
    have hle : latticeUnitSubgroup K M v α j ≤ H := (Subgroup.closure_le H).mpr (fun w hw => hw)
    exact hle h
  · intro h
    exact Subgroup.subset_closure h

theorem isUnit_one_add_of_mem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ galoisOrbitLattice K M v α j) : IsUnit (1 + x) := by
  obtain ⟨s, hs, -⟩ := exists_inverse_one_add_mem α hα c hmul j hj x hx
  exact ⟨⟨1 + x, s, hs, by rw [mul_comm]; exact hs⟩, rfl⟩

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
