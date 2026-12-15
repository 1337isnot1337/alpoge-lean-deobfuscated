/- Reading edition
Shows that uniformly bounded families of configurations, rescaled along an iterated
ultrafilter, have convergent pairing expectations, producing a rank relation that realizes
these limits at every positive scale.
-/

module

public import P.Auxiliary.B.BreakpointConfigsAndProductUltrafiltersPart2
public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2
import P.Auxiliary.S.ScaledPairConvexityPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {D S C R : Type}

private theorem tendsto_ultrafilterProd {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (ultrafilterProd 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => eventually_ultrafilterProd_iff.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def scaledSeq {𝒜 : S → Type} (u : C → ∀ σ, Compatibility (𝒜 σ)) (c : C) (z : ℕ × S) : Compatibility (𝒜 z.2) :=
  (u c z.2).scale_transfer_props (1 / (z.1 + 1))

def BoundedSupport (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, Compatibility (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).radius2 ≤ B

def BoundedPairing (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, Compatibility (𝒜 σ)) (t : R → ∀ σ, Compatibility (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (pair2 1 ((t k σ).scale_transfer_props η) ((u c σ).scale_transfer_props η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.PositivelyHomogeneous) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)}

private theorem tendsto_one_div_succ_hyperfilter : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) hyperUltrafilter (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem BoundedSupport.scaled (h : BoundedSupport (𝒱 : Filter S) u) :
    VanishingRadius (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) (scaledSeq u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (ultrafilterProd hyperUltrafilter 𝒱) (𝓝 0) :=
    tendsto_ultrafilterProd (.of_forall fun _ => tendsto_const_nhds) tendsto_one_div_succ_hyperfilter
  refine squeeze_zero' (.of_forall fun z => Compatibility.radius_nonneg _) ?_ (by simpa using h0.const_mul B)
  refine eventually_ultrafilterProd_iff.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).scale_transfer_props (1 / ((m : ℝ) + 1))).radius2 ≤ B * ((m : ℝ) + 1)⁻¹
  rw [Compatibility.radius_scale _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem BoundedSupport.exists_uniform_bound_finite (h : BoundedSupport (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).radius2 ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem BoundedPairing.exists_uniform_bound_finite (h : BoundedPairing F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (pair2 1 ((t (r k) σ).scale_transfer_props η) ((u (c i) σ).scale_transfer_props η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section TagSection
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (Limit2.scaledPairConfig (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem exists_val_bound (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨uBound, hUBound⟩ := hu.exists_uniform_bound_finite fun i => (a i).c
  obtain ⟨tBound, hTBound⟩ := ht.exists_uniform_bound_finite fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.exists_uniform_bound_finite (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max uBound tBound)
  exact ⟨_, fun η hη => (hUBound.and (hTBound.and (hB η hη))).mono fun σ h =>
    Limit2.scaledPair_ex_le_holder F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem exists_iterated_limit (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := exists_val_bound b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => WeightedTensor.ex_nonneg _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (exists_ultrafilter_limit 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_ultrafilterLimit_of_bounded 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => exists_ultrafilter_limit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact Limit2.scaledPair_ex_convex F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := Limit2.exists_limit_of_convex_bounded hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem exists_scaled_limit (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (matrixPair s (fun k => (scaledSeq t (b k).c z).up (-(s * (b k).h)))
        (fun i => (scaledSeq u (a i).c z).up (s * (a i).h)) m).ex F s) (ultrafilterProd hyperUltrafilter 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := exists_iterated_limit b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) hyperUltrafilter (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_one_div_succ_hyperfilter.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_ultrafilterProd ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (Limit2.scaled_ex_eq_rescaled F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end TagSection

include hF in
theorem exists_limit_relation (hu : BoundedSupport (𝒱 : Filter S) u) (ht : BoundedSupport (𝒱 : Filter S) t)
    (hb : BoundedPairing F (𝒱 : Filter S) u t) : ∃ r : TaggedMatrixRank C R, r.IsEigen ∧ ∀ s > (0 : ℝ),
      ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) s (scaledSeq u) (scaledSeq t)
        r := by
  obtain ⟨r, hr, hScaledSeqBound⟩ := exists_eigen_rank_ultralimit F (ultrafilterProd hyperUltrafilter 𝒱) one_pos (scaledSeq u) (scaledSeq t) hu.scaled
    ht.scaled fun c k => (hb c k).imp fun B hB => eventually_ultrafilterProd_iff.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, hScaledSeqBound, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := exists_scaled_limit hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end AuxiliaryTheory.PlanarValuation
