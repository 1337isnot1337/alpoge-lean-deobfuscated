/- Reading edition
Defines threshold functions and spectral data supported on [lo, p·lo], then constructs
such data from a dense restriction family with an extremal base pair.
-/

module

public import P.PrimeCoordinates.R.RightContinuousFiltrationRestrictions
public import P.PrimeCoordinates.H.HilbertRealizationAndFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

def exists_power_series_correction (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem admissible_threshold_step {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : IsAdmissibleExtension n (exists_power_series_correction p t) :=
  IsAdmissibleExtension.of_ae_bounds (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold exists_power_series_correction; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : EquivariantFiltrationPair a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, IsAdmissibleExtension n φ → Compatible3 (J.I φ) X
  hPreservesExtremal2 : (J.I fun _ => 1).IsExtremal
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (exists_power_series_correction p t))
  upper : ∀ t, lo ≤ t → Le (J.I (exists_power_series_correction p t)) ((p * t).toNNReal • X)

theorem ControlData.nonempty_spec_of_dense_restrictions [IsAlgClosed K] (hM : M.mass2 = 1) {X P₀ : EquivariantFiltrationPair a} {lo : ℝ} {D : Set ℝ}
    (R₀ : ControlData X P₀ lo D) (hD : Dense D) (hP : P₀.IsExtremal) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_right_continuous_of_dense hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => pairing4 (R.E t) (R.E t), fun s t h => R.pairing_self_mono trivial trivial h, hR⟩
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = pairing4 P₀ P₀ := fun t h =>
    pairing_congr_eqv (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (pairing4 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, hJCompat, hW⟩ := exists_integral_of_compatible_monotone (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.trace_zero_on_real_span s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (pairing_self_nonneg _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : IsAdmissibleExtension G.measure fun _ => (1 : ℝ) := IsAdmissibleExtension.const zero_le_one
  have hI : ∀ t, IsAdmissibleExtension G.measure ((Iic t).indicator 1) := fun t => hA.indicator3 measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := eqv_trans (J.torsion_eq_iff_mod_eq (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (eqv_trans (hJCompat (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (exists_power_series_correction p t)) (R.Q t) := fun t => by
    have hs := J.sum_certificate_of_ae_add hA ((hI t).smul ((p : ℝ≥0) - 1)) (admissible_threshold_step (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [exists_power_series_correction, hx, hc])
    exact sum_certificate_unique (sum_certificate_congr_eqv hs h1P (eqv_trans (J.eqv_smul _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (eqv_smul (hJCompat t) _)) (eqv_refl _)) (R.sum t trivial)
  have hLeOfEqvRight : ∀ {A B C : EquivariantFiltrationPair a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, sum_certificate_congr_eqv h (eqv_refl _) (eqv_refl _) e⟩
  have hLeOfEqvLeft : ∀ {A B C : EquivariantFiltrationPair a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, sum_certificate_congr_eqv h e (eqv_refl _) (eqv_refl _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           hPreservesExtremal2 := hP.congr hM (eqv_symm h1P)
           lower := fun t ht => hLeOfEqvRight (by simpa only [min_eq_left ht] using R.lower t trivial)
             (eqv_symm (hQ t))
           upper := fun t ht => hLeOfEqvLeft (R.upper t trivial ht) (eqv_symm (hQ t)) }⟩

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
