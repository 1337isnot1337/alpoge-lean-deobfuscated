/- Reading edition
Reindexes TransportedFamily and, for finite nonempty L, HasDisjointRanges t, and c >
0, builds B' with c⁻¹ • coneSum at γ ∘ fractionalScale p c for d ≠ 0 and admissible φ.
-/

module

public import P.PrimeCoordinates.C.CompatibleFiltrationPairSumsAndProfiles
public import P.PrimeCoordinates.R.RoundedProfilesAndExtremalWitnesses
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
open MetricCone EquivariantFiltrationPair
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {L : Type}

theorem map_filtration_box_sum {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (φ :
    M.toSubmoduleModel.Hom N.toSubmoduleModel) (h) (s : Finset L) (u : L → M.F) :
    FiniteRankModel.mapFiltration φ h (coneSum s u) = coneSum s fun l => FiniteRankModel.mapFiltration φ h (u l) := by
  unfold coneSum
  induction s.toList with
  | nil => exact isoTransfer_zero φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, isoTransfer_add, ih, List.map_cons, List.foldr_cons]

theorem transported_F_eq_mapFiltration (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (d : CoordSpace p) :
    B.F γ d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem transported_H_eq_mapFiltration (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (φ : CoordDual p) :
    B.H γ φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem exists_reindexed_family (B : TransportedFamily p M) (ι : ℕ ↪ ℕ) : ∃ B' : TransportedFamily p M, ∀ γ, isAdmissibleWeight p γ →
    (∀ d, B'.F γ d = B.F γ (embedVector ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (embedForm ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.reindex B.mass ι, B.φ, B.size2⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [transported_F_eq_mapFiltration _ hγ, transported_F_eq_mapFiltration _ hγ]
    exact congrArg (fun X : EquivariantFiltrationPair _ => FiniteRankModel.mapFiltration B.φ _ (X.F d))
        (B.B.reindex_realize B.mass ι ⟨γ, hγ⟩)
  · rw [transported_H_eq_mapFiltration _ hγ, transported_H_eq_mapFiltration _ hγ]
    exact congrArg (fun X : EquivariantFiltrationPair _ => FiniteRankModel.mapFiltration B.φ _ (X.H φ))
        (B.B.reindex_realize B.mass ι ⟨γ, hγ⟩)

def rescaledProfile {c : ℝ≥0} (hc : 0 < c) (γ : BoundedProfile (p := p)) : BoundedProfile (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ fractionalScale p c), (profile_comp_normalized_scaling (p := p) γ.2 hc).smul _⟩

theorem rescaledProfile_indicator_cases {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedProfile (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (rescaledProfile hc γ).1 μ = 0 ∨ ∃ n : ℤ, (rescaledProfile hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (rescaledProfile hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (fractionalScale p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : fractionalScale p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (normalized_scaling_mem_of_mem (NNReal.coe_pos.2 hc) hμ).1), fractionalScale, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_mul_map_normalized_scaling {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedProfile (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (fractionalScale p c) =
      n * ∫ μ, ((rescaledProfile hc γ).1 μ * (rescaledProfile hc γ').1 μ : ℝ) ∂m := by
  have hMulMeasurable : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_normalized_scaling _).aemeasurable hMulMeasurable.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [rescaledProfile, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem exists_scaled_disjoint_copy_family (B : TransportedFamily p M) [Fintype L] [Nonempty L] {t : L →
    ℕ ↪ ℕ} (ht : HasDisjointRanges t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : TransportedFamily p M, ∀ γ, isAdmissibleWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • coneSum Finset.univ fun l => B.F (γ ∘ fractionalScale p c) (embedVector (t l) d)) ∧
      ∀ φ, IsAdmissibleForm p φ → B'.H γ φ = c⁻¹ • coneSum Finset.univ fun l => B.H (γ ∘ fractionalScale p c) (embedForm (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_diagonalCopyAction (p := p) ht Finset.univ
  let Y : BoundedProfile → L → EquivariantFiltrationPair (B.a.comp δ) := fun γ => coordCopy ht hδ (B.B.realize (rescaledProfile hc γ))
  have compat : ∀ γ γ' l l', Compatible3 (Y γ l) (Y γ' l') := fun γ γ' => compatible_coordCopy ht hδ (B.B.realizations_compatible _ _)
  have prod : ∀ γ γ' l l', pairing4 (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((rescaledProfile hc γ).1 μ * (rescaledProfile hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [pairing_coordCopy_eq_ite ht hδ (B.B.realizations_compatible _ _), B.B.inner_eq_integral_mul]
  choose Z hF hH hV hU using fun γ => exists_compatible_box_sum B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have hYZCompatible : ∀ γ γ' l, Compatible3 (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := profileRealizationOfIntegralPairing Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (fractionalScale p c))
    (by rw [Measure.smul_apply, map_normalized_scaling_compl_null B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (hYZCompatible γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.size2⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [transported_F_eq_mapFiltration _ hγ, smul_finset_box_sum2]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((map_filtration_box_sum _ _ _ _).trans (finsetBoxSum_congr fun l _ => ?_))
      exact (transported_F_eq_mapFiltration B (rescaledProfile hc ⟨γ, hγ⟩).2 _).symm.trans (B.F_smul_weight
          (profile_comp_normalized_scaling hγ hc) _ (embedVector_ne_zero hd))
    · rw [transported_H_eq_mapFiltration _ hγ, smul_finset_box_sum2]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((map_filtration_box_sum _ _ _ _).trans (finsetBoxSum_congr fun l _ => ?_))
      exact (transported_H_eq_mapFiltration B (rescaledProfile hc ⟨γ, hγ⟩).2 _).symm.trans (B.H_smul_weight
          (profile_comp_normalized_scaling hγ hc) _ (hφ.embedForm _))
  · have one : ∀ l, pairing4 (Y γ l) (Z γ') = ∫ μ, ((rescaledProfile hc γ).1 μ * (rescaledProfile hc γ').1 μ :
      ℝ) ∂B.B.m := fun l => by
      rw [pairing4, inner_comm]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (hYZCompatible γ γ')).2, integral_mul_map_normalized_scaling hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.is_extremal_of_geometric_values B.mass _ fun μ => rescaledProfile_indicator_cases hc hγ).reindex B.mass (t l)

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
