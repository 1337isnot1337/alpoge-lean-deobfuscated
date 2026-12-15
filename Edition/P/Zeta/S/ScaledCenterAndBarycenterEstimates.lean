/- Reading edition
Establishes Lipschitz and zero volume properties of scaled centers and combines distance
and Busemann estimates to control the squared distance from a barycenter.
-/

module

public import P.Zeta.C.CopyFrameDefinitions
public import P.Zeta.B.BarycenterStabilityForPlaceFunctionals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CopyFrame
variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

theorem scaled_center_dist_le (u v : E.w.W.M.F) :
    dist (E.embedScaled u) (E.embedScaled v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.stageFactor.center_properties (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).center2 (E.A • v).center2 ≤ dist (E.A • u) (E.A • v) :=
    Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _
  calc dist (E.embedScaled u) (E.embedScaled v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := dist_smul_smul _ _ _

theorem dist_to_scaled_center_le : dist F.x' (E.embedScaled F.p) ≤ (E.A : ℝ) * norm2 F.averageCopy := by
  refine (scaled_center_dist_le _ _).trans (le_of_eq ?_)
  rw [dist_comm, dist_self_box]

theorem dist_to_component_center_le (j : Fin F.M) : dist F.x' (F.embeddedCopyPoint j) ≤ (E.A : ℝ) * dist (F.gatheredCopy j) F.averageCopy := by
  refine (scaled_center_dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := dist_box_eq_of_compatible F.p F.averageCopy F.p (F.gatheredCopy j)
  rw [dist_self, zero_add, dist_comm F.averageCopy] at h
  exact h

theorem busemann_difference_lipschitz {n n' : E.S.X} (hn : E.S.volume3 n = 0) (hn' : E.S.volume3 n' = 0) :
    |(E.S.b F.Y n - E.S.b F.cutAtSix n) - (E.S.b F.Y n' - E.S.b F.cutAtSix n')| ≤ norm2 F.baseGather * dist n n' := by
  have h := (E.S.stageFactor.center_properties F.Y F.cutAtSix).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.center2 F.cutAtSix.center2 ≤ norm2 F.baseGather := by
    refine (Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _).trans (le_of_eq ?_)
    rw [CopyFrame.Y, box_comm, dist_comm, dist_self_box]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem scaled_center_volume_zero (u : E.w.W.M.F) : E.S.volume3 (E.embedScaled u) = 0 :=
  (E.S.stageFactor.center_properties (E.A • u) (E.A • u)).2.1

theorem variance_factor_nonneg : 0 ≤ F.varianceTerm := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem barycenter_dist_sq_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.gatheredCopy j) F.averageCopy ≤ Real.sqrt (F.varianceTerm + δ))
    (hSumLe24 : ∑ j, (E.S.b (F.gatheredCopy j) F.imageBarycenter - E.S.b F.averageCopy F.imageBarycenter) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.varianceTerm - ε ≤ E.S.b (F.gatheredCopy j) (F.embeddedCopyPoint j) - E.S.b F.averageCopy (F.embeddedCopyPoint j)) :
    dist F.imageBarycenter F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.stageFactor.T.toMeasuredLattice.X := ⟨E.S.nu2 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.hOneLeM7⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine Local2.BarycenterBounds.place_dist_sq_firstMoment_le E.S.stageFactor hs F.gatheredCopy F.averageCopy F.embeddedCopyPoint
    (fun j _ => ⟨E.S.stageFactor.center_mem _, scaled_center_volume_zero _⟩) F.variance_factor_nonneg hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact hSumLe24) (fun j _ => hβ j) ⟨E.S.stageFactor.center_mem _, scaled_center_volume_zero _⟩ (fun j _ => ?_)
  exact (F.dist_to_component_center_le j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem busemann_average_eq (n : E.S.X) : E.S.b F.averageCopy n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.stageFactor.busemann_smul_shift ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [Filtration2.translate_zero] at h
  simpa [CopyFrame.averageCopy] using h


end CopyFrame

end ZetaTheory.ZeroDensityData2

end
