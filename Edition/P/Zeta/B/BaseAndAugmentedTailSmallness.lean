/- Reading edition
Combines a uniform smallness bound for B with bounds for every augmented gathered U tail
under the band approximation hypothesis.
-/

module

public import P.Zeta.G.GatheredUTails
public import P.Zeta.A.AugmentedTailSmallness
public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

private theorem base_small : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    Small2 E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := isFlatAt_boxSum_gather_partition (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have hu1 : Uniform2 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    Locality.nondegenerate_snd_of_pair (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : Uniform2 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    Locality.nondegenerate_fst_of_pair (E' := F.X.U) hu1
  have hu3 := (nondegenerate_family_iff
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hXZero : Uniform2 (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.weight3 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.initialSizeParams) (fun _ => hXZero) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [coneSum, DescentStepData.B] using h.1

theorem small (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    Small2 E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, Small2 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := base_small (L := L)
  obtain ⟨c₂, h₂⟩ := UniformBounds4.augmented_tail_small hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms

end
