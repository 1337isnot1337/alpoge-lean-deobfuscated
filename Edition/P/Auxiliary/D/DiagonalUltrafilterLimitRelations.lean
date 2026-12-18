/- Reading edition
Defines 1/(n+1)-scaled scaledSeq, BoundedSupport (giving VanishingRadius), and
BoundedPairing. For positively homogeneous F under both bounds, convexity on (0,1] gives one
rank with exponential tag scaling and ConvergesToForm along ultrafilterProd for all s > 0.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
import P.Auxiliary.S.ScalingConvexityOfPairExponentials

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {D S C R : Type}

private theorem tendsto_ultrafilterProd {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (ultrafilterProd 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => eventually_ultrafilterProd_iff.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm hgm
  exact hm (hU.2.mem_nhds hgm)

def scaledSeq {𝒜 : S → Type} (u : C → ∀ σ, WeightedTensorFamily (𝒜 σ)) (c : C) (z : ℕ × S) : WeightedTensorFamily (𝒜 z.2) :=
  (u c z.2).scaleGeometryAndWeights (1 / (z.1 + 1))

def BoundedSupport (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, WeightedTensorFamily (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).radius2 ≤ B

def BoundedPairing (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, WeightedTensorFamily (𝒜 σ))
    (t : R → ∀ σ, WeightedTensorFamily (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (pair2 1 ((t k σ).scaleGeometryAndWeights η) ((u c σ).scaleGeometryAndWeights η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.PositivelyHomogeneous) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, WeightedTensorFamily (𝒜 σ)} {t : R → ∀ σ, WeightedTensorFamily (𝒜 σ)}

private theorem tendsto_one_div_succ_hyperfilter : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) hyperUltrafilter (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem BoundedSupport.scaled (h : BoundedSupport (𝒱 : Filter S) u) :
    VanishingRadius (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) (scaledSeq u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (ultrafilterProd hyperUltrafilter 𝒱) (𝓝 0) :=
    tendsto_ultrafilterProd (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_one_div_succ_hyperfilter.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => WeightedTensorFamily.radius_nonneg _) (eventually_ultrafilterProd_iff.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).radius_scale hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem BoundedSupport.exists_uniform_bound_finite (h : BoundedSupport (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).radius2 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem BoundedPairing.exists_finite_pairing_bound (h : BoundedPairing F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (pair2 1 ((t (r k) σ).scaleGeometryAndWeights η) ((u (c i) σ).scaleGeometryAndWeights η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section TaggedMatrices
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ScaledPairConvexity.scaledPairConfig (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem exists_val_bound (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨uBound, hUBound⟩ := hu.exists_uniform_bound_finite fun i => (a i).c
  obtain ⟨tBound, hTBound⟩ := ht.exists_uniform_bound_finite fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.exists_finite_pairing_bound (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (hUBound.and (hTBound.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    ScaledPairConvexity.scaledPair_ex_le_holder F _ _ _ _ m (R := max 0 (max uBound tBound)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem exists_iterated_limit (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := exists_val_bound b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := WeightedTensor.ex_nonneg ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultrafilterLimit 𝒱 (val F u t b a m η))) :=
    tendsto_ultrafilterLimit_of_bounded 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => ultrafilterLimit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ hSumOne => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq hSumOne
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ hSumOne))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => ScaledPairConvexity.scaledPair_ex_convex F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := ScaledPairConvexity.exists_limit_of_convex_bounded (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem exists_scaled_limit (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (matrixPair s (fun k => (scaledSeq t (b k).c z).up (-(s * (b k).h)))
        (fun i => (scaledSeq u (a i).c z).up (s * (a i).h)) m).ex F s) (ultrafilterProd hyperUltrafilter 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := exists_iterated_limit b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) hyperUltrafilter (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_one_div_succ_hyperfilter.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto_ultrafilterProd ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (ScaledPairConvexity.scaled_ex_eq_rescaled F _ _ _ _ m hF hs _).symm

end TaggedMatrices

include hF in
theorem exists_limit_relation (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ r : TaggedMatrixRank C R, r.IsTagHomogeneous ∧ ∀ s > (0 : ℝ),
      ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) s (scaledSeq u) (scaledSeq t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have hEventuallyBounded (c k) : ∃ B : ℝ, ∀ᶠ z in (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)),
      (pair2 1 (scaledSeq t k z) (scaledSeq u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, eventually_ultrafilterProd_iff.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := exists_eigen_rank_ultralimit F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱) one_pos (scaledSeq u) (scaledSeq t)
    hu.scaled ht.scaled hEventuallyBounded
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := exists_scaled_limit hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end AuxiliaryTheory.PlanarValuation
