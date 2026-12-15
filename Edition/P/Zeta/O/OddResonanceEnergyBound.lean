/- Reading edition
Integrates the pointwise estimate to bound the energy of an odd-resonance table by a sum
over three points of coordinate pairings minus δ times its weighted first moment.
-/

module

public import P.Zeta.R.ResonanceCoordinateSplit
public import P.ZeroEstimates.R.RecombinedProfileStabilityAndEnergy
public import P.ZeroEstimates.L.LogMeasureTotalMass
public import P.Zeta.R.ResonanceEnergyPointwise

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem oddResonance_energy_le (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (hSumAddDeltaLe : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    tableGram p n (oddResonanceTable r L.a L.c L.weightDepth B e) (oddResonanceTable r L.a L.c L.weightDepth B e) ≤
      ∑ v ∈ N, (tableGram p n (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b) (oddResonanceTable r L.a L.c L.weightDepth B e) +
          tableGramRev p n (complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) (oddResonanceTable r L.a L.c L.weightDepth B e)) -
        δ * rhoWeightedEnergy p n (oddResonanceTable r L.a L.c L.weightDepth B e) := by
  classical
  haveI : IsFiniteMeasure (logMeasure p) := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure
  have hWindowMeasurable : MeasurableSet (admissibleWindow p) := ZeroEstimates.Cone.WindowEstimates2.measurableSet_admissibleWindow2
  set kl := oddResonanceTable r L.a L.c L.weightDepth B e with hKlDef
  have hKlMeasurable : ∀ i j, Measurable (kl i j) := fun i j => ResonanceEnergy.measurable_oddResonanceTable L hB.1 r e i j
  have hKlBounded : ∀ i j, ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (kl i j μ : ℝ) ≤ C := fun i j => ResonanceEnergy.oddResonanceTable_bounded2 L r e i j
  have hShiftedFamilySpec := fun v => resonance_split_properties L hB hrp he (e - c v)
  have hShiftedFamilyMeasurable : ∀ v i j, Measurable (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j) := fun v i j => ((hShiftedFamilySpec v).1 i).1 j
  have hShiftedFamilyBounded : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (hShiftedFamilySpec v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hFamilyMeasurable : ∀ v i j, Measurable ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((hShiftedFamilySpec v).2.1 i).1 j
  have hFamilyBounded : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (hShiftedFamilySpec v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ admissibleWindow p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((logMeasure p).restrict (admissibleWindow p)) :=
    fun f g hf hg ⟨boundF, hCf⟩ ⟨boundG, hCg⟩ => ResonanceEnergy.integrable_bounded_product hf hg hCf hCg
  have e1 := ResonanceEnergy.tableEnergy_eq_sum_integral (n := n) kl kl hKlMeasurable hKlMeasurable hKlBounded hKlBounded
  have e2 : ∀ v, tableGram p n (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂logMeasure p := fun v =>
    ResonanceEnergy.tableEnergy_eq_sum_integral _ _ (hShiftedFamilyMeasurable v) hKlMeasurable (hShiftedFamilyBounded v) hKlBounded
  have hPairingSumEq : ∀ v, tableGramRev p n ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂logMeasure p := fun v =>
    ResonanceEnergy.tableEnergy_eq_sum_integral _ (kl ∘ Fin.rev) (hFamilyMeasurable v) (fun i j => hKlMeasurable _ j) (hFamilyBounded v) (fun i j => hKlBounded _ j)
  have hRhoIntegralSumEq : rhoWeightedEnergy p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂logMeasure p := by
    unfold rhoWeightedEnergy
    simp only [ResonanceEnergy.logInner_cutOut_eq_integral]
    calc 2 * ∑ i : Fin (r + 1), rho2 r i * ∑ j ∈ Finset.range n,
          ∫ μ in admissibleWindow p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * rho2 r i * ∫ μ in admissibleWindow p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * rho2 r i * ∫ μ in admissibleWindow p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (hKlMeasurable i j) hμm (hKlBounded i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, hRhoIntegralSumEq]
  simp only [e2, hPairingSumEq]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have hKlSqIntegrable : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((logMeasure p).restrict (admissibleWindow p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (hKlMeasurable i j) (hKlMeasurable i j) (hKlBounded i j) (hKlBounded i j)
  have hIndexedSumIntegrable : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((logMeasure p).restrict (admissibleWindow p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (hShiftedFamilyMeasurable v i j) (hKlMeasurable i j) (hShiftedFamilyBounded v i j) (hKlBounded i j)
  have hIndexedSumIntegrable2 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((logMeasure p).restrict (admissibleWindow p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (hFamilyMeasurable v i j) (hKlMeasurable _ j) (hFamilyBounded v i j) (hKlBounded _ j)
  have hRhoTermIntegrable : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((logMeasure p).restrict (admissibleWindow p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (hKlMeasurable i j) hμm (hKlBounded i j) ⟨p, hμC⟩).const_mul _
  have hSumOverNIntegrable : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((logMeasure p).restrict (admissibleWindow p)) :=
    integrable_finset_sum _ fun v _ => (hIndexedSumIntegrable v).add (hIndexedSumIntegrable2 v)
  have h1 : ∫ μ in admissibleWindow p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p =
      ∑ v ∈ N, ∫ μ in admissibleWindow p, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p :=
    integral_finset_sum N fun v _ => (hIndexedSumIntegrable v).add (hIndexedSumIntegrable2 v)
  have h2 : ∀ v, ∫ μ in admissibleWindow p, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p =
      (∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂logMeasure p) + ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂logMeasure p := fun v => integral_add (hIndexedSumIntegrable v) (hIndexedSumIntegrable2 v)
  have h3 : ∫ μ in admissibleWindow p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂logMeasure p =
      (∫ μ in admissibleWindow p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p) - ∫ μ in admissibleWindow p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p :=
    integral_sub hSumOverNIntegrable (hRhoTermIntegrable.const_mul _)
  have h4 : ∫ μ in admissibleWindow p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p = (δ : ℝ) * ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p :=
    integral_const_mul _ _
  have hSumOfIntegrals : ∑ v ∈ N, ((∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂logMeasure p) + ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂logMeasure p) -
      (δ : ℝ) * ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p =
      ∫ μ in admissibleWindow p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho2 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂logMeasure p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [hSumOfIntegrals]
  refine integral_mono_ae hKlSqIntegrable (hSumOverNIntegrable.sub (hRhoTermIntegrable.const_mul _)) (ae_restrict_of_forall_mem hWindowMeasurable fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := ResonanceEnergy.resonance_pointwise_energy_le L hB he N hN c δ hSumAddDeltaLe j hμ (r := r)
  have hPointwiseSum : ∀ v, ∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [hPointwiseSum, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end ZetaTheory.LayerDecomposition
