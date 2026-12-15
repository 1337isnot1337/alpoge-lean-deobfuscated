/- Reading edition
Shows transported families commute with induced filtration maps and can be reindexed along
embeddings or rescaled by a positive factor summed over disjoint embeddings, with a
matching weight rescaling formula.
-/

module

public import P.PrimeCoordinates.G.GluedFamiliesAndGramIntegrals
public import P.PrimeCoordinates.R.RoundedProfileExtremalityAndError
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LogCircle

open MetricCone EquivariantFiltrationPair

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {L : Type}

theorem map_filtration_box_sum {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h)
    (s : Finset L) (u : L → M.F) :
    FiniteRankModel.mapFiltration φ h (coneSum s u) = coneSum s fun l => FiniteRankModel.mapFiltration φ h (u l) := by
  unfold coneSum; induction s.toList <;> simp_all [FiniteRankModel.isoTransfer_zero, FiniteRankModel.isoTransfer_add]

theorem transported_F_eq_mapFiltration (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (d : CoordSpace p) :
    B.F γ d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 ⟨γ, hγ⟩).F d) := by
  simp [TransportedFamily.F, hγ]

theorem transported_H_eq_mapFiltration (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (φ : CoordDual p) :
    B.H γ φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 ⟨γ, hγ⟩).H φ) := by
  simp [TransportedFamily.H, hγ]

theorem exists_subquotient_orderHom (B : TransportedFamily p M) (ι : ℕ ↪ ℕ) : ∃ B' : TransportedFamily p M, ∀ γ, isAdmissibleWeight p γ →
    (∀ d, B'.F γ d = B.F γ (embedVector ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (embedForm ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.upper_companion ι, B.B.upper_companion B.mass ι, B.φ, B.size2⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [transported_F_eq_mapFiltration _ hγ, transported_H_eq_mapFiltration _ hγ, ProfileRealization.reindex_realize B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def changeCoordinates3 {c : ℝ≥0} (hc : 0 < c) (γ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ liftArgumentPerm p c), (profile_comp_normalized_scaling (p := p) γ.2 hc).smul _⟩

theorem fineCoordinates_indicator_cases {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : GaloisWeightFamily (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (changeCoordinates3 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (changeCoordinates3 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [changeCoordinates3, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : liftArgumentPerm p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have hPermNonneg : 0 ≤ liftArgumentPerm p c μ := by unfold liftArgumentPerm; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hPermNonneg]
    unfold liftArgumentPerm; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem integral_mul_map_normalized_scaling {c : ℝ≥0} (hc : 0 < c) (γ γ' : GaloisWeightFamily (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (liftArgumentPerm p c) =
      n * ∫ μ, ((changeCoordinates3 hc γ).1 μ * (changeCoordinates3 hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_normalized_scaling (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [changeCoordinates3, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem exists_scaled_disjoint_copy_family (B : TransportedFamily p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : IsSeparatedSupport t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : TransportedFamily p M, ∀ γ, isAdmissibleWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • coneSum Finset.univ fun l => B.F (γ ∘ liftArgumentPerm p c) (embedVector (t l) d)) ∧
      ∀ φ, IsAdmissibleForm p φ →
        B'.H γ φ = c⁻¹ • coneSum Finset.univ fun l => B.H (γ ∘ liftArgumentPerm p c) (embedForm (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_nat_cutoff_of_le_atTop (p := p) ht Finset.univ
  have := B.B.fin
  let Y : GaloisWeightFamily (p := p) → L → EquivariantFiltrationPair (B.a.comp δ) := fun γ l =>
    glue2 ht hδ (B.B.weight3 (changeCoordinates3 hc γ)) l
  have hYYRelation : ∀ γ γ' l l', (Y γ l).Compatible3 (Y γ' l') := fun γ γ' l l' =>
    compatible_glue ht hδ (B.B.realizations_compatible _ _) l l'
  choose Z hPointAux hBase7 hSumNondeg3 hZU using fun γ => exists_combined B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => hYYRelation γ γ i j)
  have hYZRelation : ∀ γ γ' l, (Y γ l).Compatible3 (Z γ') := fun γ γ' l =>
    ((hSumNondeg3 γ' (Y γ l) fun j => hYYRelation γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).Compatible3 (Z γ') := fun γ γ' => (hSumNondeg3 γ (Z γ') (hYZRelation γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (liftArgumentPerm p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', map_normalized_scaling_compl_null B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).pairing4 (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).pairing4 (Z γ') = (B.B.weight3 (changeCoordinates3 hc γ)).pairing4 (B.B.weight3 (changeCoordinates3 hc γ')) :=
      fun l => by
      rw [EquivariantFiltrationPair.pairing4, MetricCone.inner_comm, ← EquivariantFiltrationPair.pairing4, (hSumNondeg3 γ' (Y γ l) fun j => hYYRelation γ' γ j l).2]
      simp [Y, pairing_glue_eq_dite ht hδ (B.B.realizations_compatible _ _), EquivariantFiltrationPair.pairing4, MetricCone.inner_comm]
    rw [(hSumNondeg3 γ (Z γ') (hYZRelation γ γ')).2, integral_mul_map_normalized_scaling hc γ γ' B.B.m]
    simp [hl, B.B.inner_eq_integral_mul]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (GaloisWeightFamily.const 1), profileRealizationOfIntegralPairing Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, pairing_glue_eq_dite ht hδ (B.B.realizations_compatible _ _), hij])
        fun i => (B.B.is_extremal_of_geometric_values B.mass _ fun μ hμ => fineCoordinates_indicator_cases hc hγ hμ).upper_companion B.mass (t i)),
      B.φ, B.size2⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have hPermNonneg := profile_comp_normalized_scaling hγ hc' <;>
  have hInvSmul := B.B.smul c⁻¹ ⟨γ ∘ liftArgumentPerm p c, hPermNonneg⟩ (changeCoordinates3 hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [transported_F_eq_mapFiltration _ hγ]; refine (congrArg _ (hPointAux ⟨γ, hγ⟩ d)).trans ?_
    simp only [map_filtration_box_sum, smul_box_sum, transported_F_eq_mapFiltration B hPermNonneg]
    exact congrArg _ (funext fun l => (congrArg _ (hInvSmul.F (embedVector_ne_zero hd))).trans
      (FiniteRankModel.isoTransfer_smul _ _ _ _))
  · rw [transported_H_eq_mapFiltration _ hγ]; refine (congrArg _ (hBase7 ⟨γ, hγ⟩ φ)).trans ?_
    simp only [map_filtration_box_sum, smul_box_sum, transported_H_eq_mapFiltration B hPermNonneg]
    exact congrArg _ (funext fun l => (congrArg _ (hInvSmul.H (hφ.embedForm _))).trans
      (FiniteRankModel.isoTransfer_smul _ _ _ _))

end AuxiliaryTheory.PrimeCoordinates.LogCircle
