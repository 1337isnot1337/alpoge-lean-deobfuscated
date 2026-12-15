/- Reading edition
Constructs an evaluation transfer for mass-one dimension theories over infinite fields
using degree inequalities and evaluations of approximable families.
-/

module

public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
import P.Auxiliary.S.SupportingFiltrationsForProjective
import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

private theorem degree_sup_inf_add_le (x y : ApproximableFamily (FrobeniusData.one2 K) M) (T : Finset K) :
    ApproximableFamily.degree4 (x ⊔ y) + ApproximableFamily.degree4 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (ApproximableFamily.ev (s : OnePoint K) x ⊓ ApproximableFamily.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      ApproximableFamily.degree4 x + ApproximableFamily.degree4 y := by
  have h := ApproximableFamily.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit A) = FiniteRankModel.size2 A) :
    BoundedLatticeHom (ApproximableFamily (FrobeniusData.one2 K) M) (ApproximableFamily (FrobeniusData.one2 K) M) where
  toFun := ApproximableFamily.hom φ hφ
  map_sup' := ApproximableFamily.hom_sup φ hφ
  map_inf' := ApproximableFamily.hom_inf φ hφ
  map_top' := ApproximableFamily.hom_top φ hφ
  map_bot' := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [ApproximableFamily.val_hom, CompleteValuedLattice.val_bot])

private theorem ev_generatedFiltration_step (c : SaturatedFiltration M) (s : K) (a : ℝ) :
    ApproximableFamily.ev (s : OnePoint K) ((c.generatedFiltration (FrobeniusData.one2 K) 0).step a) = (c.eval2 (s, 1)).step a := rfl

private theorem lintegral_degree_le (c : SaturatedFiltration M) :
    ∫⁻ a, ApproximableFamily.degree4 ((c.generatedFiltration (FrobeniusData.one2 K) 0).step a) ≤ ENNReal.ofReal c.degree4 := by
  obtain ⟨fin, le⟩ := c.generatedFiltration_finite_degree_le (Λ := FrobeniusData.one2 K) 0
  simp only [FrobeniusData.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem ev_indicator (s : OnePoint K) (U : M.Sub Unit) (x : ApproximableFamily (FrobeniusData.one2 K) M) :
    ApproximableFamily.localPairing s (Filtration2.indicator2 U) x = val (U ⊓ ApproximableFamily.ev s x) := by
  rw [ApproximableFamily.extension_of_step_window s (a := 0) (Filtration2.step_indicator_of_nonpos U le_rfl)
    (fun b hb => Filtration2.step_indicator_of_one_lt U (by linarith)), Filtration2.inner_indicator_indicator]
  exact congrArg val (inf_comm _ _)

private theorem sum_val_sub_degree_le_gram {k : ℕ} (D : Data2 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = Filtration2.indicator2 (U v)) (hg : ∀ v, D.g v = chartMatrix (c v : OnePoint K))
    {x : ApproximableFamily (FrobeniusData.one2 K) M} (hx : ApproximableFamily.degree4 x ≠ ∞) :
    ∑ v, val (U v ⊓ ApproximableFamily.ev (c v : OnePoint K) x) - (ApproximableFamily.degree4 x).toReal ≤
      pairing2 (Filtration2.indicator2 x) (D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra hNonzero
    exact D.pairwise_first_rows_independent hNonzero (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = Filtration2.indicator2 (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.supportFiltration_supports_score (FrobeniusData.one2 K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [Data2.ratio_scalar_descends, hg]; exact (chart_first_coord_eq_zero_iff _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).localPairing_sum_sub_degree_le_gram hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, ev_indicator] using h

theorem nonempty_evaluationTransfer {K : Type} [Field K] [Infinite K] (M : FiniteRankModel.{0} K) (hM : M.mass2 = 1) :
    Nonempty (EvaluationTransfer M hM) :=
  ⟨{ S := ApproximableFamily (FrobeniusData.one2 K) M, valueEqOne := ApproximableFamily.lattice_unitDim_eq.trans hM
     ev := fun s => ApproximableFamily.ev (s : OnePoint K)
     val_apply2 := fun s => ApproximableFamily.val_apply2 (s : OnePoint K)
     evalTop2 := fun s => ApproximableFamily.top_apply2 (s : OnePoint K)
     constantLift := ApproximableFamily.constHom (FrobeniusData.one2 K) M
     evalConstantLift := fun _ _ => rfl
     dg := ApproximableFamily.degree4
     energy_basic_eq_zero := fun U => ApproximableFamily.energy_basic_eq_zero U
     energy_le_of_tendsto := ApproximableFamily.energy_le_of_tendsto
     drop := degree_sup_inf_add_le
     push := fun φ hφ => ⟨push φ (hφ Unit), ApproximableFamily.val_hom φ (hφ Unit), fun _ _ => rfl,
       ApproximableFamily.degree_hom_le φ (hφ Unit)⟩
     hn := fun D => ⟨D.supportFiltration.generatedFiltration (FrobeniusData.one2 K) 0, fun s a => ev_generatedFiltration_step _ s a, lintegral_degree_le _,
       fun U c hz hg _ hx => sum_val_sub_degree_le_gram D U c hz hg hx⟩ }⟩

end AuxiliaryTheory.PrimeCoordinates
