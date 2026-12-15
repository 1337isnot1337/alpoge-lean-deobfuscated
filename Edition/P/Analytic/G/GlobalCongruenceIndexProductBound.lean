/- Reading edition
Bounds the index of n-th powers joined with the intersection of congruence subgroups over
a finite set S of primes by the product of the corresponding local indices.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.W.WeakApproximationWithSigns
import P.Analytic.I.IndexOfIntersectionUnderApproximation

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem index_global_congruence_le_prod_local (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≤
      ∏ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k)) ≤ nthPowerSubgroup K n ⊔ localCongruenceInter K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp (hx' p hp)
        obtain ⟨w, rfl⟩ := hy
        refine ⟨w, fun _ => ?_⟩
        rw [← hyz]
        have e : (powMonoidHom n : Kˣ →* Kˣ) w * z * (w ^ n)⁻¹ = z := by
          rw [powMonoidHom_apply, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [e]
        exact hz
      · exact ⟨1, fun h => absurd h hp⟩
    choose w hw using hw
    obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ localCongruenceInter K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have hSupLeInf : nthPowerSubgroup K n ⊔ localCongruenceInter K S k ≤ ⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm hSupLeInf hle]
  refine (RayNormReciprocity.NormIndex.index_iInf_eq_prod S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end Deduction2.ZetaDivisibility.CoverStatement
