/- Reading edition
Proves bounded convex functions on (0,1] have limits at zero, shows scaled pair
configurations depend affinely on the scale with convex evaluation, and gives a
homogeneity rescaling and an exponential sum bound.
-/

module

public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2
import P.Auxiliary.L.LimitFormProductAndRowDominancePart2
import P.Auxiliary.T.TaggedReflectionAndScalingPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Limit2

theorem exists_limit_of_convex_bounded {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → Compatibility A) (β : κ → ℝ) (a : ι → Compatibility A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def scaledPairConfig (η : ℝ) : WeightedTensor :=
  matrixPair 1 (fun k => ((b k).scale_transfer_props η).up (-β k)) (fun i => ((a i).scale_transfer_props η).up (α i)) m

def scaledPairPoints (η : ℝ) : (matrixPair 1 b a m).V → EuclideanPlane := (scaledPairConfig b β a α m η).y

def scaledPairWeights (η : ℝ) : ∀ v, (matrixPair 1 b a m).X v → ℝ := (scaledPairConfig b β a α m η).wt

theorem scaledPairConfig_eq_reweight (η : ℝ) :
    scaledPairConfig b β a α m η =
      (matrixPair 1 b a m).withGeometry (scaledPairPoints b β a α m η) (scaledPairWeights b β a α m η) (matrixPair 1 b a m).w0 := rfl

theorem scaledPairPoints_affine (x y θ : ℝ) :
    scaledPairPoints b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPairPoints b β a α m x + θ • scaledPairPoints b β a α m y := by
  funext v
  change scaledPairPoints b β a α m _ v = (1 - θ) • scaledPairPoints b β a α m x v + θ • scaledPairPoints b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [scaledPairPoints, scaledPairConfig, matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock, Compatibility.up, Compatibility.scale_transfer_props, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem scaledPairWeights_affine (x y θ : ℝ) :
    scaledPairWeights b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPairWeights b β a α m x + θ • scaledPairWeights b β a α m y := by
  funext v o
  change scaledPairWeights b β a α m _ v o = (1 - θ) * scaledPairWeights b β a α m x v o + θ * scaledPairWeights b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [scaledPairWeights, scaledPairConfig, matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock, Compatibility.up, Compatibility.scale_transfer_props, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem scaledPair_ex_convex (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (scaledPairConfig b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (scaledPairConfig b β a α m x).ex F 1 + θ * (scaledPairConfig b β a α m y).ex F 1 := by
  have h := WeightedTensor.ex_log_convex F (matrixPair 1 b a m) (scaledPairPoints b β a α m x) (scaledPairPoints b β a α m y)
    (scaledPairWeights b β a α m x) (scaledPairWeights b β a α m y) (matrixPair 1 b a m).w0 (matrixPair 1 b a m).w0 hθ one_pos
  rw [← scaledPairPoints_affine, ← scaledPairWeights_affine, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (WeightedTensor.ex_nonneg ..)
    (WeightedTensor.ex_nonneg ..) (sub_add_cancel 1 θ))

theorem scaled_ex_eq_rescaled (hF : F.PositivelyHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (matrixPair s (fun k => ((b k).scale_transfer_props δ).up (-(s * β k)))
      (fun i => ((a i).scale_transfer_props δ).up (s * α i)) m).ex F s =
      (scaledPairConfig b β a α m (δ / s)).ex F 1 := by
  have h := ex_matrix_pair_scale F hF hs 1 1 (fun k => ((b k).scale_transfer_props (δ / s)).up (-β k))
    (fun i => ((a i).scale_transfer_props (δ / s)).up (α i)) m
  simp only [TaggedRankDuality.scale_up, TaggedRankDuality.scale_scale, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem scaledPair_ex_le_holder {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).radius2 ≤ R)
    (ha : ∀ i, (a i).radius2 ≤ R) (hB : ∀ k i, (pair2 1 ((b k).scale_transfer_props η) ((a i).scale_transfer_props η)).ex F 1 ≤ B) :
    (scaledPairConfig b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [WeightedTensor.ex_change_scale F hG one_pos, div_one]
  refine Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) ((ex_matrix_pair_le_sum_pairs F zero_le_one
    (fun k => ((b k).scale_transfer_props η).up (-β k)) (fun i => ((a i).scale_transfer_props η).up (α i)) m
    (fun k => (Compatibility.radius_scale _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (Compatibility.radius_nonneg _) hη.2).trans (hb k)))
    (fun i => (Compatibility.radius_scale _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (Compatibility.radius_nonneg _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← ex_unit_matrix_eq_pair, matrix_pair_ex_up2, ex_unit_matrix_eq_pair, WeightedTensor.ex_change_scale F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end AuxiliaryTheory.PlanarValuation.Limit2
