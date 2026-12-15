/- Reading edition
Proves degree submodularity with evaluation corrections, bounds integrated degree of
generated filtrations, and compares indicator pairings, assembling these to show an
evaluation transfer exists for unit mass objects over infinite fields.
-/

module

public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
import P.Auxiliary.P.ProjectiveFiltrationScoreStability
import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

private theorem degree_sup_inf_add_le (x y : ApproximableFamily (FrobeniusData.one2 K) M) (T : Finset K) :
    ApproximableFamily.degree4 (x ⊔ y) + ApproximableFamily.degree4 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (ApproximableFamily.ev (s : OnePoint K) x ⊓ ApproximableFamily.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ ApproximableFamily.degree4 x + ApproximableFamily.degree4 y := by
  have h := ApproximableFamily.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit A) = FiniteRankModel.size2 A) :
    BoundedLatticeHom (ApproximableFamily (FrobeniusData.one2 K) M) (ApproximableFamily (FrobeniusData.one2 K) M) where
  toFun := ApproximableFamily.hom φ hφ
  map_sup' := ApproximableFamily.hom_sup φ hφ
  map_inf' := ApproximableFamily.hom_inf φ hφ
  map_top' := ApproximableFamily.mem_hom_of_mem_hom_top φ hφ
  map_bot' := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [ApproximableFamily.val_hom, CompleteValuedLattice.val_bot])

private theorem ev_generatedFiltration_step (c : SaturatedFiltration M) (s : K) (a : ℝ) :
    ApproximableFamily.ev (s : OnePoint K) ((c.generatedFiltration (FrobeniusData.one2 K) 0).step a) = (c.eval2 (s, 1)).step a := rfl

private theorem lintegral_degree_le (c : SaturatedFiltration M) :
    ∫⁻ a, ApproximableFamily.degree4 ((c.generatedFiltration (FrobeniusData.one2 K) 0).step a) ≤ ENNReal.ofReal c.degree4 := by
  obtain ⟨fin, le⟩ := c.generatedFiltration_finite_degree_le (Λ := FrobeniusData.one2 K) 0
  rw [FrobeniusData.one_qpow, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem local_pairing_indicator (s : OnePoint K) (U : M.Sub Unit) (x : ApproximableFamily (FrobeniusData.one2 K) M) :
    ApproximableFamily.localPairing s (Filtration2.indicator2 U) x = val (U ⊓ ApproximableFamily.ev s x) := by
  rw [ApproximableFamily.extension_of_step_window s (a := 0) (Filtration2.step_indicator_of_nonpos U le_rfl)
    (fun b hb => Filtration2.step_indicator_of_one_lt U (by simpa using hb)), Filtration2.inner_indicator_indicator, inf_comm]
  rfl

private theorem sum_val_sub_degree_le_gram {k : ℕ} (D : Data2 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = Filtration2.indicator2 (U v)) (hg : ∀ v, D.g v = chartMatrix (c v : OnePoint K)) {x : ApproximableFamily (FrobeniusData.one2 K) M}
    (hx : ApproximableFamily.degree4 x ≠ ∞) : ∑ v, val (U v ⊓ ApproximableFamily.ev (c v : OnePoint K) x) - (ApproximableFamily.degree4 x).toReal ≤
      pairing2 (Filtration2.indicator2 x) (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.pairwise_first_rows_independent ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0 := fun v => by simp [Data2.ratio_scalar_descends, hg, nd, chartMatrix, point2]
  have H := D.supportFiltration_supports_score (FrobeniusData.one2 K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.localPairing_sum_sub_degree_le_gram hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, local_pairing_indicator] at h
  exact h

theorem nonempty_evaluationTransfer {K : Type} [Field K] [Infinite K] (M : FiniteRankModel.{0} K) (hM : M.mass2 = 1) :
    Nonempty (EvaluationTransfer M hM) :=
  ⟨{ S := ApproximableFamily (FrobeniusData.one2 K) M
     mass_eq_one2 := ApproximableFamily.lattice_unitDim_eq.trans hM
     ev := fun s => ApproximableFamily.ev (s : OnePoint K)
     val_apply2 := fun s => ApproximableFamily.val_apply2 (s : OnePoint K)
     evTop := fun s => ApproximableFamily.top_apply2 (s : OnePoint K)
     constantLift := ApproximableFamily.constHom _ M
     ev_constantLift := fun _ _ => rfl
     dg := ApproximableFamily.degree4
     energy_basic_eq_zero := ApproximableFamily.energy_basic_eq_zero
     energy_le_of_tendsto := ApproximableFamily.energy_le_of_tendsto
     drop := degree_sup_inf_add_le
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), ApproximableFamily.val_hom φ (hφ Unit), fun _ _ => rfl, ApproximableFamily.degree_hom_le φ (hφ Unit)⟩
     hn := fun D => ⟨D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0, ev_generatedFiltration_step D.supportFiltration, lintegral_degree_le D.supportFiltration,
       fun U c hz hg _ hx => sum_val_sub_degree_le_gram D U c hz hg hx⟩ }⟩

end AuxiliaryTheory.PrimeCoordinates
