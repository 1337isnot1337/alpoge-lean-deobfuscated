/- Reading edition
A bounded convex function on (0,1] has a right limit at 0. Proves convexity for scaled
matrix pairs at scale 1 and rescales s > 0 by positive homogeneity. A uniform bound on
individual pairs gives a (1 + 4R)-power bound for 0 < η ≤ 1 and radii ≤ R, R ≥ 0.
-/

module

public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
import P.Auxiliary.P.PairingProductsAndRowComparison
import P.Auxiliary.T.TaggedRankDualityAndScaling

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ScaledPairConvexity

theorem exists_limit_of_convex_bounded {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → WeightedTensorFamily A) (β : κ → ℝ) (a : ι → WeightedTensorFamily A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def scaledPairConfig (η : ℝ) : WeightedTensor := matrixPair 1 (fun k => ((b k).scaleGeometryAndWeights η).up (-β k)) (fun i => ((a i).scaleGeometryAndWeights η).up (α i)) m

def scaledPairPoints (η : ℝ) : (matrixPair 1 b a m).V → EuclideanPlane := (scaledPairConfig b β a α m η).y

def scaledPairWeights (η : ℝ) : ∀ v, (matrixPair 1 b a m).X v → ℝ := (scaledPairConfig b β a α m η).wt

theorem scaledPairConfig_eq_reweight (η : ℝ) :
    scaledPairConfig b β a α m η = (matrixPair 1 b a m).withGeometry (scaledPairPoints b β a α m η) (scaledPairWeights b β a α m η) (matrixPair 1 b a m).w0 := rfl

theorem scaledPairPoints_affine (x y θ : ℝ) :
    scaledPairPoints b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPairPoints b β a α m x + θ • scaledPairPoints b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : EuclideanPlane) + !₂[0, 1] = (1 - θ) • ((0 : EuclideanPlane) + !₂[0, 1]) + θ • ((0 : EuclideanPlane) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : EuclideanPlane) = (1 - θ) • (0 : EuclideanPlane) + θ • (0 : EuclideanPlane)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem scaledPairWeights_affine (x y θ : ℝ) :
    scaledPairWeights b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPairWeights b β a α m x + θ • scaledPairWeights b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem scaledPair_ex_convex (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (scaledPairConfig b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (scaledPairConfig b β a α m x).ex F 1 + θ * (scaledPairConfig b β a α m y).ex F 1 := by
  have h := WeightedTensor.ex_log_convex F (matrixPair 1 b a m) (scaledPairPoints b β a α m x) (scaledPairPoints b β a α m y) (scaledPairWeights b β a α m x)
    (scaledPairWeights b β a α m y) (matrixPair 1 b a m).w0 (matrixPair 1 b a m).w0 hθ one_pos
  rw [← scaledPairPoints_affine, ← scaledPairWeights_affine, ← add_mul, sub_add_cancel, one_mul, ← scaledPairConfig_eq_reweight, ← scaledPairConfig_eq_reweight, ← scaledPairConfig_eq_reweight] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (WeightedTensor.ex_nonneg ..)
    (WeightedTensor.ex_nonneg ..) (sub_add_cancel ..))

theorem scaled_ex_eq_rescaled (hF : F.PositivelyHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (matrixPair s (fun k => ((b k).scaleGeometryAndWeights δ).up (-(s * β k))) (fun i => ((a i).scaleGeometryAndWeights δ).up (s * α i)) m).ex F s =
      (scaledPairConfig b β a α m (δ / s)).ex F 1 := by
  rw [scaledPairConfig, ← ex_matrix_pair_scale F hF hs 1 1]
  simp only [TaggedRankDuality.scale_up, TaggedRankDuality.scale_scale, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem pair_ex_up (s G c d : ℝ) (t u : WeightedTensorFamily A) :
    (pair2 s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (pair2 s t u).ex F G := by
  rw [← ex_unit_matrix_eq_pair, ← ex_unit_matrix_eq_pair, matrix_pair_ex_up2]

theorem scaledPair_ex_le_holder {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).radius2 ≤ R)
    (ha : ∀ i, (a i).radius2 ≤ R) (hB : ∀ k i, (pair2 1 ((b k).scaleGeometryAndWeights η) ((a i).scaleGeometryAndWeights η)).ex F 1 ≤ B) :
    (scaledPairConfig b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have hUpLeR (e : WeightedTensorFamily A) (he : e.radius2 ≤ R) (c : ℝ) : ((e.scaleGeometryAndWeights η).up c).radius2 ≤ R :=
    (e.radius_scale hη.1.le).trans_le ((mul_le_of_le_one_left e.radius_nonneg hη.2).trans he)
  rw [WeightedTensor.ex_change_scale F hG one_pos, div_one]
  refine Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) ?_ hG.le
  refine (ex_matrix_pair_le_sum_pairs F zero_le_one _ _ m (fun k => hUpLeR _ (hb k) _) (fun i => hUpLeR _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [pair_ex_up, WeightedTensor.ex_change_scale F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end AuxiliaryTheory.PlanarValuation.ScaledPairConvexity
