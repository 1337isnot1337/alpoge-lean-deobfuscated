/- Reading edition
Shows the period parallelotope of a Siegel matrix τ is measurable with finite volume, by
exhibiting it inside the continuous image of a compact real box.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory Matrix

private def periodLatticeMap {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (realPair : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (realPair.1 j : ℂ)) + τ *ᵥ fun j => (realPair.2 j : ℂ)

private theorem continuous_periodLatticeMap {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (periodLatticeMap τ) := by
  unfold periodLatticeMap
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem periodParallelotope_subset_image {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    periodParallelotope τ r ⊆ periodLatticeMap τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem period_parallelotope_finite_volume : periodCellMeasurable := by
  intro g τ r hτ
  refine ⟨ThetaAnalysis.measurableSet_periodParallelotope hτ r, ?_⟩
  have hK : IsCompact (periodLatticeMap τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_periodLatticeMap τ)
  exact (measure_mono (periodParallelotope_subset_image τ r)).trans_lt hK.measure_lt_top

end ArithmeticCore.AbelianHeights2
