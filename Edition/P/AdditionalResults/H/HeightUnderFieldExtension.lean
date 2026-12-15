/- Reading edition
Shows archimedean place multiplicities above a place sum to the extension degree, so
multiplicative heights raise to the power [L:K] under extension, normalizing logarithmic
heights by [K:ℚ].
-/

import Mathlib
import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open NumberField Height Module

section Ext
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem sum_mult_over_extension_places [DecidableEq (InfinitePlace K)] (v : InfinitePlace K) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v), w.mult =
      finrank K L * v.mult := by
  classical
  rw [← InfinitePlace.sum_inertiaDeg_eq_finrank K L v, Finset.sum_mul]
  refine Finset.sum_congr ?_ ?_
  · ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    constructor
    · intro h
      exact ⟨congrArg Subtype.val h⟩
    · intro h
      have : w.LiesOver v := h
      exact InfinitePlace.LiesOver.comap_eq w v
  · intro w hw
    have hw' : w ∈ InfinitePlace.placesOver L v := Set.mem_toFinset.mp hw
    have : w.LiesOver v := hw'
    rw [InfinitePlace.inertiaDeg_eq_finrank, ← InfinitePlace.mult_mul_finrank v w, mul_comm]

theorem prod_infinite_places_comap (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun w : InfinitePlace L => w.comap (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  rw [mul_comm]
  convert sum_mult_over_extension_places (L := L) v

theorem mulHeight_algebraMap_integral {ι : Type} [Finite ι] (y : ι → 𝓞 K) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap K L (y i)) = mulHeight (fun i => (y i : K)) ^ finrank K L := by
  have hx : (fun i => (y i : K)) ≠ 0 := by
    intro h
    apply hy
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact_mod_cast hi
  have hx' : (fun i => algebraMap K L (y i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap K L).injective (by simpa using congrFun h i)
  set y' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (y i) with hDecomp4
  have hcoe : ∀ i, ((y' i : 𝓞 L) : L) = algebraMap K L (y i) := fun i => rfl
  have hy' : y' ≠ 0 := by
    intro h
    apply hx'
    funext i
    rw [← hcoe i, h]
    simp
  have hNormY := absNorm_mul_finprod_finitePlace_eq_one hy
  have hNormYPrime := absNorm_mul_finprod_finitePlace_eq_one hy'
  have hSpanMap : Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hrank : finrank (𝓞 K) (𝓞 L) = finrank K L :=
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
  have hnorm : Ideal.absNorm (Ideal.span (Set.range y')) =
      Ideal.absNorm (Ideal.span (Set.range y)) ^ finrank K L := by
    rw [hSpanMap, Ideal.absNorm_algebraMap, hrank]
  have hK := eq_inv_of_mul_eq_one_right hNormY
  have hL := eq_inv_of_mul_eq_one_right hNormYPrime
  simp only [hcoe] at hL
  rw [hnorm, Nat.cast_pow] at hL
  have hinf : ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (y i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (y i : K)) ^ v.mult) ^ finrank K L := by
    rw [← prod_infinite_places_comap (L := L) (fun v => ⨆ i, v (y i : K))]
    simp only [InfinitePlace.comap_apply]
  rw [NumberField.mulHeight_eq hx', NumberField.mulHeight_eq hx, hinf, hL, hK, mul_pow, inv_pow]

theorem mul_height_algebra_map {ι : Type} [Finite ι] (x : ι → K) :
    mulHeight (fun i => algebraMap K L (x i)) = mulHeight x ^ finrank K L := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  set c : K := algebraMap (𝓞 K) K b with hcEq
  have hc : c ≠ 0 := by
    rw [hcEq]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  have hyx : (fun i => (y i : K)) = c • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hcEq, ← Algebra.smul_def]
    exact hy i
  have hy0 : y ≠ 0 := by
    intro h
    apply hx
    have h2 : c • x = 0 := by
      rw [← hyx]
      funext i
      simp [h]
    exact (smul_eq_zero.mp h2).resolve_left hc
  have hc' : algebraMap K L c ≠ 0 := by simpa using hc
  calc mulHeight (fun i => algebraMap K L (x i))
      = mulHeight (algebraMap K L c • fun i => algebraMap K L (x i)) :=
        (mulHeight_smul_eq_mulHeight _ hc').symm
    _ = mulHeight (fun i => algebraMap K L (y i : K)) := by
        congr 1
        funext i
        rw [Pi.smul_apply, smul_eq_mul, ← map_mul, show ((y i : 𝓞 K) : K) = c * x i from
          by simpa using congrFun hyx i]
    _ = mulHeight (fun i => (y i : K)) ^ finrank K L := mulHeight_algebraMap_integral y hy0
    _ = mulHeight x ^ finrank K L := by rw [hyx, mulHeight_smul_eq_mulHeight _ hc]

end Ext

theorem logHeight_base_change_scaling : TwoEmbeddingInterpolation.Resultant3.LogHeightEmbeddingScaling := by
  intro K L ι _ _ _ _ _ s x
  let _ : Algebra K L := s.toAlgebra
  have h := mul_height_algebra_map (L := L) x
  have hrank : finrank ℚ L = finrank ℚ K * finrank K L := (Module.finrank_mul_finrank ℚ K L).symm
  rw [show (fun i => s (x i)) = fun i => algebraMap K L (x i) from rfl,
    logHeight_eq_log_mulHeight, h, Real.log_pow, ← logHeight_eq_log_mulHeight, hrank]
  push_cast
  ring

end TwoEmbeddingInterpolation.M
