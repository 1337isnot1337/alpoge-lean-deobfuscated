/- Reading edition
Combines section dimension estimates and monotonicity under nonnegative α twists to
establish the volume upper bound for a finite cover.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly
import P.GeometricBounds.P.PullbackSectionDimensionBound
import P.GeometricBounds.N.NormalizedLimsupCoverComparison

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n : ℕ}

private lemma alpha_nonneg (U : BranchedDomain X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma sections_subset_add_nonneg_alpha [TopologicalSpace X] (U : BranchedDomain X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.bergmanSpaceWithPotential ψ ⊆ U.bergmanSpaceWithPotential (ψ + t • U.α) := by
  rintro f ⟨hfDeg, zero, hfLt⟩
  refine ⟨hfDeg, zero, lt_of_le_of_lt ?_ hfLt⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (alpha_nonneg U x)]

theorem cover_volume_upper_bound_step : CoverVolumeUpperBoundStep := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have hUProp : U.IsFiniteCover := hU.1
  have hUAlpha : U.IsLogSumOfSquares U.α := (l.hData27 (n + 1) X U hUProp).2.2.2.2.2.2.1
  have hScaleProp : ∀ a b : ℝ, U.IsAdmissibleFunction (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span hUAlpha)))
  have hfin := (l.chartAux (n + 1) X U hUProp).2
  obtain ⟨c, hc⟩ := PullbackDimension.exists_uniform_pullback_dim_bound l cs.separation U π e hU hπ
  have key := NormalizedLimsupComparison.iInf_limsup_div_pow_le_mul (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).bergmanSpaceWithPotential (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.IsAdmissibleFunction (φ + ε • U.α) := by simpa using hScaleProp 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have hcLe : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).bergmanSpaceWithPotential (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α)) :=
      hc ψ (hScaleProp s ε)
    have hCombEq : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α) ⊆ U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α)) := by
      rw [← hCombEq]
      exact sections_subset_add_nonneg_alpha U _ (by linarith)
    have := (hfin _ (hScaleProp s (2 * ε))).1
    have h3 : dim (U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α)) ≤ dim (U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).bergmanSpaceWithPotential (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).bergmanSpaceWithPotential (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).bergmanSpaceWithPotential (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end ArithmeticCore.MilnorWood2.Normalization2
