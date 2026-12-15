/- Reading edition
Splits the scaled linear table into capped and excess parts, proves both bounded and
dominated, and uses a gram identity with centred weights to bound the high layer norm by
its pairing with the interpolated layer.
-/

module
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.S.ShellPackageLowerBounds
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.H.HighWeightTableBounds
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighLayerGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

def cappedLinearTable (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def excessLinearTable (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem smul_linearTable_split (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • linearStageWeights r b c = cappedLinearTable r a b c + excessLinearTable r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linearStageWeights, cappedLinearTable, excessLinearTable]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem cappedLinearTable_bounded (L : LayerData p n) : IsDecreasingTable n (cappedLinearTable r L.a L.b L.c) := by
  intro i
  obtain ⟨bSupport2, ⟨bConst, hBConst⟩, hba, hbz⟩ := L.bBounded
  obtain ⟨cWitness, ⟨hCa, hBc⟩, hca, hcz⟩ := L.cBounded
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * bConst) + L.a * hCa, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (bSupport2 m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (cWitness m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (hBConst m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have hNonneg6 := hbz m (L.rankLeN.trans hm)
    have hc0 := hcz m (L.rankLeN.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [cappedLinearTable, hNonneg6, hc0, hz]

theorem excessLinearTable_bounded (L : LayerData p n) : IsDecreasingTable n (excessLinearTable r L.a L.b) := by
  intro i
  obtain ⟨bSupport2, ⟨bConst, hBConst⟩, hba, hbz⟩ := L.bBounded
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * bConst), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (bSupport2 m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (hBConst m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have hNonneg6 := hbz m (L.rankLeN.trans hm)
    funext μ
    simp [excessLinearTable, hNonneg6]

theorem cappedLinearTable_dominated (L : LayerData p n) : isModuliDominated p (cappedLinearTable r L.a L.b L.c) := by
  intro i j μ _
  simp only [cappedLinearTable]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem excessLinearTable_dominated (L : LayerData p n) : isModuliDominated p (excessLinearTable r L.a L.b) := by
  intro i j μ _
  simp only [excessLinearTable]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem capped_castSucc_le_succ_add (L : LayerData p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    cappedLinearTable r L.a L.b L.c i.castSucc l μ ≤ cappedLinearTable r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [cappedLinearTable]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem ae_mem_Ico_logMeasure : ∀ᵐ μ ∂(logMeasure p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold logMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_cut_mul_cut {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * (ZeroEstimates.cut2 p g μ : ℝ)) (logMeasure p) := by
  obtain ⟨boundF, hBf⟩ := hfB
  obtain ⟨boundG, hBg⟩ := hgB
  have hCutFMeasurable : Measurable (ZeroEstimates.cut2 p f) := hf.indicator ZeroEstimates.Cone.measurableSet_admissibleWindow
  have hCutGMeasurable : Measurable (ZeroEstimates.cut2 p g) := hg.indicator ZeroEstimates.Cone.measurableSet_admissibleWindow
  refine Integrable.of_bound (hCutFMeasurable.coe_nnreal_real.mul hCutGMeasurable.coe_nnreal_real).aestronglyMeasurable
    ((boundF : ℝ) * boundG) ?_
  filter_upwards [ae_mem_Ico_logMeasure (p := p)] with μ hμ
  have h1 : ZeroEstimates.cut2 p f μ ≤ boundF := by
    unfold ZeroEstimates.cut2
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : ZeroEstimates.cut2 p g μ ≤ boundG := by
    unfold ZeroEstimates.cut2
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem rho_sum_zero_aux (r : ℕ) : ∑ i : Fin (r + 1), ZetaTheory.ProjectiveLineShells.rho2 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ZetaTheory.ProjectiveLineShells.rho2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem rho_rev_eq_neg (i : Fin (r + 1)) : ZetaTheory.ProjectiveLineShells.rho2 r (Fin.rev i) = -ZetaTheory.ProjectiveLineShells.rho2 r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [ZetaTheory.ProjectiveLineShells.rho2, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem gram_split_identity_high (L : LayerData p n) :
    3 * (tableGram p n (cappedLinearTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) +
      tableGramRev p n (excessLinearTable r L.a L.b) (highWeightTable r L.a L.b L.c)) - rhoWeightedEnergy p n (highWeightTable r L.a L.b L.c) =
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) := by
  have hYBound27 : IsDecreasingTable n (cappedLinearTable r L.a L.b L.c) := cappedLinearTable_bounded L
  have hPairBound13 : IsDecreasingTable n (excessLinearTable r L.a L.b) := excessLinearTable_bounded L
  have hTripleBound4 : IsDecreasingTable n (highWeightTable r L.a L.b L.c) := HighWeightBounds.highWeightTable_bounded L
  set Y := cappedLinearTable r L.a L.b L.c with hY
  set X := excessLinearTable r L.a L.b with hX
  set K := highWeightTable r L.a L.b L.c with hK
  have hEntriesBounded : ∀ {T : ProfileFamily r}, IsDecreasingTable n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have hTableMeasurable : ∀ {T : ProfileFamily r}, IsDecreasingTable n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have hToNNRealMeasurable : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have hToNNRealBoundedOnIco : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have hYKIntegrable : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (Y i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_mul_cut (hTableMeasurable hYBound27 i j) (hTableMeasurable hTripleBound4 i j) (hEntriesBounded hYBound27 i j) (hEntriesBounded hTripleBound4 i j)
  have hXProductIntegrable : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (X i j) μ : ℝ) *
      (ZeroEstimates.cut2 p (K (Fin.rev i) j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_mul_cut (hTableMeasurable hPairBound13 i j) (hTableMeasurable hTripleBound4 _ j) (hEntriesBounded hPairBound13 i j) (hEntriesBounded hTripleBound4 _ j)
  have hKProductIntegrable : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (K i j) μ : ℝ) *
      (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_mul_cut (hTableMeasurable hTripleBound4 i j) hToNNRealMeasurable (hEntriesBounded hTripleBound4 i j) hToNNRealBoundedOnIco
  have hKKIntegrable : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_mul_cut (hTableMeasurable hTripleBound4 i j) (hTableMeasurable hTripleBound4 i j) (hEntriesBounded hTripleBound4 i j) (hEntriesBounded hTripleBound4 i j)
  have hWeightedProductSum : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((ZeroEstimates.cut2 p (Y i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) +
      3 * ((ZeroEstimates.cut2 p (X i j) μ : ℝ) * (ZeroEstimates.cut2 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ZetaTheory.ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ admissibleWindow p
    swap
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hm]
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ highRange (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, highWeightTable]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have hMuLower : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have hCNonneg : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, hMEqMin⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = scaledTentWeight (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, hMEqMin]; rfl
    have hMAddXEqAB : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hMEqMin, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have hGLeThreeAB : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [hMEqMin]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ ZetaTheory.ProjectiveLineShells.rho2 r i ∧ ZetaTheory.ProjectiveLineShells.rho2 r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have hICastNonneg : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [ZetaTheory.ProjectiveLineShells.rho2]
      constructor <;> linarith
    have hKEqAffine : ∀ i, (K i j μ : ℝ) = A + g * ZetaTheory.ProjectiveLineShells.rho2 r i := fun i => by
      have e : K i j μ = (A + g * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, highWeightTable]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 hGLeThreeAB) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ ZetaTheory.ProjectiveLineShells.rho2 r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le hCNonneg]
    have hYFormula : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + ZetaTheory.ProjectiveLineShells.rho2 r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, cappedLinearTable, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hMEqMin, ZetaTheory.ProjectiveLineShells.rho2]
        ring
    have hXFormula : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + ZetaTheory.ProjectiveLineShells.rho2 r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, excessLinearTable, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, ZetaTheory.ProjectiveLineShells.rho2]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * ZetaTheory.ProjectiveLineShells.rho2 r i) (fun i _ => by
        rw [hYFormula i, hXFormula i, hKEqAffine i, hKEqAffine (Fin.rev i), rho_rev_eq_neg, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * ZetaTheory.ProjectiveLineShells.rho2 r i ^ 2) * hMAddXEqAB +
          ZetaTheory.ProjectiveLineShells.rho2 r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, rho_sum_zero_aux, mul_zero]
  have hL : 3 * (tableGram p n Y K + tableGramRev p n X K) - rhoWeightedEnergy p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((ZeroEstimates.cut2 p (Y i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) +
      3 * ((ZeroEstimates.cut2 p (X i j) μ : ℝ) * (ZeroEstimates.cut2 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ZetaTheory.ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((ZeroEstimates.cut2 p (Y i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) +
        3 * ((ZeroEstimates.cut2 p (X i j) μ : ℝ) * (ZeroEstimates.cut2 p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (ZetaTheory.ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p =
        ∑ i : Fin (r + 1), (3 * logInner p (ZeroEstimates.cut2 p (Y i j)) (ZeroEstimates.cut2 p (K i j)) +
          3 * logInner p (ZeroEstimates.cut2 p (X i j)) (ZeroEstimates.cut2 p (K (Fin.rev i) j)) -
          2 * (ZetaTheory.ProjectiveLineShells.rho2 r i * logInner p (ZeroEstimates.cut2 p (K i j)) (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((ZeroEstimates.cut2 p (Y i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ)) +
          3 * ((ZeroEstimates.cut2 p (X i j) μ : ℝ) * (ZeroEstimates.cut2 p (K (Fin.rev i) j) μ : ℝ))) (logMeasure p) :=
        fun i => ((hYKIntegrable i j).const_mul 3).add ((hXProductIntegrable i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((hKProductIntegrable i j).const_mul (ZetaTheory.ProjectiveLineShells.rho2 r i)).const_mul 2),
          integral_add ((hYKIntegrable i j).const_mul 3) ((hXProductIntegrable i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((hKProductIntegrable i j).const_mul (ZetaTheory.ProjectiveLineShells.rho2 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold tableGramRev tableGram rhoWeightedEnergy ZeroEstimates.Cone.blockMinGram
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : tableGram p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (K i j) μ : ℝ) ∂logMeasure p =
        ∑ i : Fin (r + 1), logInner p (ZeroEstimates.cut2 p (K i j)) (ZeroEstimates.cut2 p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact hKKIntegrable i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => hWeightedProductSum j μ)
private theorem zero_fixedByStabilizer3 {Γ : Type} (Y : SampleDomain → Γ) : Invariant2 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.zero_smul2]

theorem high_norm_sq_le_gram_interp (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Δ : Type} {Z' : SampleDomain → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (hDataZ : Uniform2 Z) (hZZPrime : Indep Z Z') (s : IntegralProjectivePoint) :
    norm2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) ^ 2 ≤
      pairing2 (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) := by
  classical
  have hYBound27 : IsDecreasingTable n (cappedLinearTable r L.a L.b L.c) := cappedLinearTable_bounded L
  have hPairBound13 : IsDecreasingTable n (excessLinearTable r L.a L.b) := excessLinearTable_bounded L
  have hTripleBound4 : IsDecreasingTable n (highWeightTable r L.a L.b L.c) := HighWeightBounds.highWeightTable_bounded L
  have hFamilyCondition : isInterlaced p (highWeightTable r L.a L.b L.c) := HighWeightBounds.highWeightTable_dominated L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, FixedByFiniteCoordStabilizer (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with hWitness
    · exact (hy v hWitness).fixed_by_finite_coord_stabilizer hZZPrime.2.1
    · exact ⟨∅, zero_fixedByStabilizer3 _⟩
  have key := ZetaTheory.ProjectiveLineShells.gram_fibreInterp_lower_bound S hW hn hDataZ hTripleBound4 hFamilyCondition N (fun _ => cappedLinearTable r L.a L.b L.c)
    (fun _ => excessLinearTable r L.a L.b) (fun _ => hYBound27) (fun _ => hPairBound13) (fun _ => excessLinearTable_dominated L)
    (fun _ i l μ _ _ => capped_castSucc_le_succ_add L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => cappedLinearTable_dominated L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have hSumCondition : fibreInterp p N (fun v => nodeShellPoint S n (cappedLinearTable r L.a L.b L.c) Z (ℓ v) ⊞₂ nodeShellPoint S n (excessLinearTable r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.weightLevelSet p) = interpolatedLayer S L r N ℓ y Z s := by
    unfold interpolatedLayer
    apply ImportedGap.projective_op_congr
    intro v hWitness
    rw [smul_linearTable_split, nodeShellPoint_add S hYBound27 hPairBound13 hDataZ]
    simp only [hud, if_pos hWitness]
  have hn2 : norm2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) ^ 2 = tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) := by
    rw [← ZetaTheory.ProjectiveLineShells.gram_nodeShellPoint_same S hTripleBound4 hTripleBound4 hDataZ s]
    unfold pairing2
    rw [dist_self]
    ring
  rw [hn2, ← gram_split_identity_high L, ← hSumCondition]
  exact key

end ZetaTheory.LayerDecomposition.HighLayerGram
