/- Reading edition
Shows a signed theta series over a fractional ideal, weighted by an appropriately
unit-equivariant function, is invariant under translating log coordinates by unit
logarithms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.L.LogarithmicPlaceCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem thetaSeries_eq_tsum_thetaTerm (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : thetaSeries2 S w A Y = ∑' a : S, w a * gaussianTerm2 A (a : K) Y := by
  unfold thetaSeries2 gaussianTerm2
  exact tsum_congr fun a => by ring

theorem thetaIntegrand_unit_shift (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    realPlaceExpFactor A y * gaussianTerm2 A ((ε : K) * a) (fun v ↦ t * expLogPlaceCoord y v) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * (realPlaceExpFactor A (y + logEmbedding K (Additive.ofMul ε)) *
        gaussianTerm2 A a (fun v ↦ t * expLogPlaceCoord (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, expLogPlaceCoord (y + logEmbedding K (Additive.ofMul ε)) v =
      expLogPlaceCoord y v * v (ε : K) ^ 2 := by
    intro v
    unfold expLogPlaceCoord
    rw [logPlaceCoord_add_unit, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : realPlaceExpFactor A (y + logEmbedding K (Additive.ofMul ε)) =
      realPlaceExpFactor A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold realPlaceExpFactor
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [logPlaceCoord_add_unit, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have hProdEmbedUnit : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold realPlaceSignProduct
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold complexSign
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have hProdEmbedUnitMul : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have hWeightedPlaceSum : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * expLogPlaceCoord y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * expLogPlaceCoord (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold gaussianTerm2
  rw [hWeightedPlaceSum, hProdEmbedUnitMul, hProdEmbedUnit, hU]
  ring

theorem thetaSeries_unit_invariant (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    realPlaceExpFactor A (y + logEmbedding K (Additive.ofMul ε)) *
        thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord (y + logEmbedding K (Additive.ofMul ε)) v) =
      realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [thetaSeries_eq_tsum_thetaTerm, thetaSeries_eq_tsum_thetaTerm,
    ← e.tsum_eq (fun a => w a * gaussianTerm2 A (a : K) (fun v ↦ t * expLogPlaceCoord y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = realPlaceExpFactor A y * (w ((ε : K) * a) * gaussianTerm2 A ((ε : K) * a) _)
  rw [mul_left_comm (realPlaceExpFactor A y), thetaIntegrand_unit_shift, ← mul_assoc (w _) (realPlaceSignProduct _ _),
    hunit ε a a.2]
  ring

end HeckeAnalysis

end Deduction2
