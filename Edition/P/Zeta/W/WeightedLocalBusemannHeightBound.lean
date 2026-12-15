/- Reading edition
Derives a uniform logarithmic upper bound for the prime-weighted Busemann value of an
embedded rational filtration under box estimates and a small fixed projection hypothesis.
-/

module

public import P.Zeta.S.ShiftedHeightTransferSiteConstruction
public import P.Zeta.H.HeightTransferEqualizerBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_weighted_busemann_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ), BoxEstimates h supportedSet m0 →
    ∀ (p : Place2 L) (s : SumProductState h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      norm2 (fixedProj x) * (1 + h.logPrimeWeight p * s.residueCount) ≤ 1 →
        h.logPrimeWeight p * (h.stageFactor p).b ((permutingSymmetry h.toExt).φ x) s.point2 ≤
          B + 1 + C * supportedSet * R * Real.log (2 * R * (1 + h.logPrimeWeight p * s.residueCount)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := ZetaTheory.ImportedHeightTransferSite.exists_diagonal_equalizer_bounds (L := L)
  refine ⟨C, hC, fun h supportedSet m0 hL p s x R B hx hR hB2 => ?_⟩
  let e : ∀ q : Place2 L, SumProductState h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : Place2 L, ImportedHeightTransferSite h (permutingSymmetry h.toExt) q := Function.update (fun q => (e q).toReductionData7) p s.toReductionData7
  have hSp : S p = s.toReductionData7 := by simp [S]
  have hSingletonEqProduct : doubleLowerThreshold S {p} = h.logPrimeWeight p * s.residueCount := by
    simp [doubleLowerThreshold, hSp, SumProductState.selectedShiftedBase_len]
  have hHs : heightMinusLocalOffsets S {p} x = h.integratedScore x - h.logPrimeWeight p * s.agreeOff x := by
    simp only [heightMinusLocalOffsets, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.agreeOff x = (h.stageFactor p).b ((permutingSymmetry h.toExt).φ x) s.point2 := by
    have hc : x.center2 = x := by
      unfold Filtration2.center2
      rw [hx.mean, neg_zero, Filtration2.translate_zero]
    simp only [SumProductState.agreeOff, hc]
  obtain ⟨h1, -⟩ := hF h supportedSet m0 hL (permutingSymmetry h.toExt) S {p} x R B hx hR (by rwa [hSingletonEqProduct])
  rw [hHs, hSingletonEqProduct] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end ZetaTheory.ScalarExtensionEquiv
