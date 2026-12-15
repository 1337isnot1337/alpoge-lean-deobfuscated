/- Reading edition
Proves the index of n-th powers joined with the intersection of congruence subgroups over
S is finite when k exceeds the p-adic valuation of n at each prime of S.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalPowerCongruenceIndexBound
import P.Analytic.W.WeakApproximationWithSigns

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem power_congruence_index_ne_zero {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : ℕ)
    (hk : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≠ 0 := by
  classical
  set H : Subgroup Kˣ := ⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k) with hH
  have h1 : ∀ T : Finset (Ideal (𝓞 K)), T ⊆ S →
      (⨅ p ∈ T, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k)).index ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T haSpec ih =>
      intro hT
      rw [Finset.iInf_insert]
      have ha : a ∈ S := hT (Finset.mem_insert_self a T)
      exact Subgroup.index_inf_ne_zero
        (local_power_congruence_index_le hn hζ a (hS a ha) k (hk a ha)).1
        (ih (fun q hq => hT (Finset.mem_insert_of_mem hq)))
  have h2 : H ≤ nthPowerSubgroup K n ⊔ localCongruenceInter K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, ∃ w : Kˣ, ∃ z : Kˣ, z ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k ∧ w ^ n * z = x := by
      intro p hp
      have hxp : x ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
        rw [hH] at hx
        exact (Subgroup.mem_iInf.mp hx p |> Subgroup.mem_iInf.mp) hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hxp
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, z, hz, hyz⟩
    choose w z hz hwz using hx'
    let a : Ideal (𝓞 K) → Kˣ := fun p => if h : p ∈ S then w p h else 1
    obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) a (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ localCongruenceInter K S k := by
      unfold localCongruenceInter
      refine Subgroup.mem_iInf.mpr (fun p => Subgroup.mem_iInf.mpr (fun hp => ?_))
      have hRatioMem : b * (w p hp)⁻¹ ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
        have := hb p hp
        simpa [a, hp] using this
      have hRatioPowMem := Subgroup.pow_mem _ hRatioMem n
      have heq : x * (b ^ n)⁻¹ = z p hp * ((b * (w p hp)⁻¹) ^ n)⁻¹ := by
        rw [← hwz p hp, mul_pow, inv_pow, mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rw [heq]
      exact Subgroup.mul_mem _ (hz p hp) (Subgroup.inv_mem _ hRatioPowMem)
    have hBPowMem : b ^ n ∈ nthPowerSubgroup K n := ⟨b, rfl⟩
    have : x = b ^ n * (x * (b ^ n)⁻¹) := by simp
    rw [this]
    exact Subgroup.mul_mem_sup hBPowMem hc
  intro h0
  exact h1 S subset_rfl (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h2))

end

end Deduction2.ZetaDivisibility.CoverStatement
