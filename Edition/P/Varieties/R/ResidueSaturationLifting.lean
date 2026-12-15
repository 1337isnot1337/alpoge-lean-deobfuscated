/- Reading edition
Proves that integral homogeneous generators whose residue reductions have the right
saturation must themselves generate an ideal whose saturation equals the original ideal.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.H.HomogeneousIntegralCoordinates
import P.Varieties.R.ResidueMembershipLifting

open MvPolynomial Set IsLocalRing

namespace ProjectiveVarieties2.D

theorem saturation_eq_of_residue_saturation : CoreHypotheses → homogeneousIntegralSpan → residueGeneratorsLift := by
  intro o hAddLaw N n d a b K _ _ O I weightedMonomial _ q D G hG e
  have hI := ((o.additionLawsExistIff N n K I).1 d a b weightedMonomial).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have hSaturated : hom_isSaturated I = I := by
    have e : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext weightedMonomial.cut
    exact (congrArg hom_isSaturated e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := SpanReduction.eventually_homogeneous_mem_of_saturation ((o.gen N _ _ (quarterMin (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (hSaturated.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := hAddLaw N (t + i) K O I
  refine JacobianTransfer.mem_of_residue_mem_reduction (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, JacobianTransfer.map_homogeneousComponent3]
  exact I.mul_mem_left _ (hI _ hf i)

end ProjectiveVarieties2.D
