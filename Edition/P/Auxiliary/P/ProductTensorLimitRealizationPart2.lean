/- Reading edition
Transfers a limit between two sequences eventually within any multiplicative factor above
one, and derives a realisation property from limits of extremal values of product tensor
matrix pairs.
-/

module

public import P.Auxiliary.P.ProductConfigLimitRankPart2
public import P.Auxiliary.G.GaussianRealizableCutLevelsPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionModels

theorem tendsto_of_mul_sandwich {S : Type} {𝒰 : Filter S} {P Q : S → ℝ} {L : ℝ} (hP : Tendsto P 𝒰 (𝓝 L))
    (h : ∀ η : ℝ, 1 < η → ∀ᶠ j in 𝒰, P j ≤ η * Q j ∧ Q j ≤ η * P j) : Tendsto Q 𝒰 (𝓝 L) := by
  have key (x y : ℝ) (hxy : x < y) : ∃ η : ℝ, 1 < η ∧ η * x < y := by
    have h1 : ∀ᶠ η in 𝓝[>] (1 : ℝ), η * x < y := nhdsWithin_le_nhds <|
      ((continuous_id.mul continuous_const).tendsto' 1 x (one_mul x)).eventually (gt_mem_nhds hxy)
    exact (h1.and self_mem_nhdsWithin).exists.imp fun η h => ⟨h.2, h.1⟩
  rw [tendsto_order] at hP ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hab, hbL⟩ := exists_between ha
    obtain ⟨η, hη, hEtaSpec⟩ := key a b hab
    filter_upwards [hP.1 b hbL, h η hη] with j hj h'
    nlinarith [h'.1]
  · obtain ⟨b, hLowerLtB, hba⟩ := exists_between ha
    obtain ⟨η, hη, hEtaSpec2⟩ := key b a hba
    filter_upwards [hP.2 b hLowerLtB, h η hη] with j hj h'
    nlinarith [h'.2]

theorem criterion_of_coordinate_model_limits (F : Flat) {C R J : Type} {r : TaggedMatrixRank C R} {pc : J → ℝ → C} {pr : J → ℝ → R}
    {G : J → J → ℝ} {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) (ξ : J → Fin q → ℝ)
    (hξ : ∀ c i, 0 ≤ ξ c i) (hG : ∀ c c', ∑ i, ξ c i * ξ c' i * e i = G c c')
    (hlim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ)
      (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      Tendsto (fun j => (matrixPair 1
          (fun k => (productConfig (n j) j (((b k).2.1 : ℝ) • ξ (b k).1)).up (-(b k).2.2))
          (fun i => (productConfig (n j) j (((a i).2.1 : ℝ) • ξ (a i).1)).up (a i).2.2) m).ex F 1) hyperUltrafilter
        (𝓝 (r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
          (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m))) :
    IsGaussianRealizable r pc pr G := by
  obtain ⟨r', hr', hRadiusSpec⟩ := exists_euclidean_tagged_matrix_limit F n e he hn
  refine ⟨q, fun c => WithLp.toLp 2 fun i => ξ c i * √(e i), r', hr', fun c c' => ?_, ?_⟩
  · rw [← hG, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination (ξ c i * ξ c' i) * Real.mul_self_sqrt (he i).le
  intro ι κ _ _ b a m
  let tg : J × ℝ≥0 × ℝ → Tag (Fin q → ℝ) := fun x => ⟨(x.2.1 : ℝ) • ξ x.1, x.2.2⟩
  have hnn : ∀ x i, 0 ≤ (tg x).c i := fun x i => mul_nonneg x.2.1.2 (hξ _ _)
  have := tendsto_nhds_unique (hlim b a m)
    (hRadiusSpec (tg ∘ b) (tg ∘ a) m (fun k => hnn _) (fun k => hnn _))
  rw [NNReal.coe_inj] at this
  convert this using 3 <;> ext <;> simp [tg, Tag.map, mul_assoc]

end AuxiliaryTheory.PlanarValuation.PartitionModels
