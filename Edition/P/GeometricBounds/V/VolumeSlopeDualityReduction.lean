/- Reading edition
Combines volume and effectivity properties, generic line degrees, the α slope bound and
volume monotonicity to derive the stated duality criterion.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

namespace ArithmeticCore.MilnorWood2.Normalization2

theorem dual_implication : DualImplication := by
  intro additionLawsIff slopeLower _ chordSlopeBounds finalBound n X _ U β hU hβ h ε hε
  have hα : U.IsAdmissibleFunction U.α :=
    Submodule.subset_span (additionLawsIff.hData27 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have hHalf : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.IsAdmissibleFunction ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.volume3 ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have hNonvanishing : U.IsAdmissibleFunction (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have hSlope := (slopeLower n X U _ hU hNonvanishing).2.1 (ε / 2) hHalf
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, hSlope]
      exact mul_pos (pow_pos hHalf _) ht
    · have hChord := chordSlopeBounds n X U hU
      have hle := (finalBound n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(slopeLower n X U U.α hU hα).2.1 (ε / 2) hHalf, hChord.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos hHalf _) (Nat.cast_pos.mpr hChord.1)) hle
  have hSlopeKey := (slopeLower n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) hHalf
  convert hSlopeKey using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end ArithmeticCore.MilnorWood2.Normalization2
