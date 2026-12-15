/- Reading edition
Defines list sums of restricted coefficient tables and shows Gram pairings, cell
dimensions and energies split additively over them, while restriction preserves
decreasing, interlacing, dominance and gap conditions.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.S.SpecializedCoefficientTruncation
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

def listTableSum {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : ProfileFamily r :=
  (l.map fun k => windowProfileFamily2 (c k) (U k)).sum

private theorem is_decreasing_profile_zero2 : ZeroEstimates.IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem isDecreasingProfile_add4 {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, hAStep2, haZero⟩ := ha
  obtain ⟨hbMeasurable, ⟨B, hB⟩, hbProperty, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (hbMeasurable m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hAStep2 m μ) (hbProperty m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, haZero m hm, hbz m hm, add_zero]

private theorem cutOut_add2 (f g : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (f + g) = ZeroEstimates.cut2 p f + ZeroEstimates.cut2 p g :=
  Set.indicator_add' _ _ _

private theorem logInner_add_left2 {γ γ' δ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') (hδ : isAdmissibleWeight p δ) :
    logInner p (γ + γ') δ = logInner p γ δ + logInner p γ' δ := by
  unfold logInner
  rw [← integral_add (ZeroEstimates.Cone.isDecreasingProfile_smul2 h hδ) (ZeroEstimates.Cone.isDecreasingProfile_smul2 h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem logInner_add_right3 {γ γ' δ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') (hδ : isAdmissibleWeight p δ) :
    logInner p δ (γ + γ') = logInner p δ γ + logInner p δ γ' := by
  unfold logInner
  rw [← integral_add (ZeroEstimates.Cone.isDecreasingProfile_smul2 hδ h) (ZeroEstimates.Cone.isDecreasingProfile_smul2 hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem logIntegral_add {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    logIntegral p (γ + γ') = logIntegral p γ + logIntegral p γ' := by
  unfold logIntegral
  rw [← integral_add (ZeroEstimates.Cone.integrable_admissibleWeight h) (ZeroEstimates.Cone.integrable_admissibleWeight h')]
  congr 1

private theorem listTableSum_cons {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    listTableSum (k :: l) c U = windowProfileFamily2 (c k) (U k) + listTableSum l c U := by
  simp [listTableSum]

theorem isDecreasingTable_restrict {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ admissibleWindow p) : IsDecreasingTable n (windowProfileFamily2 c U) := by
  intro i
  have hg : Measurable (AuxiliaryTheory.CoordinateModels.indicatorWeight U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, AuxiliaryTheory.CoordinateModels.indicatorWeight U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [AuxiliaryTheory.CoordinateModels.indicatorWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [AuxiliaryTheory.CoordinateModels.indicatorWeight, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * AuxiliaryTheory.CoordinateModels.indicatorWeight U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * AuxiliaryTheory.CoordinateModels.indicatorWeight U μ ≤ c i m * AuxiliaryTheory.CoordinateModels.indicatorWeight U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • AuxiliaryTheory.CoordinateModels.indicatorWeight U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem isDecreasingTable_listTableSum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p) :
    IsDecreasingTable n (listTableSum l c U) := by
  induction l with
  | nil =>
    intro i
    have e : listTableSum ([] : List ι) c U = 0 := by simp [listTableSum]
    rw [e]
    exact is_decreasing_profile_zero2
  | cons k l ih =>
    rw [listTableSum_cons]
    intro i
    exact isDecreasingProfile_add4 (isDecreasingTable_restrict (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem decreasing_profiles_zero : IsDecreasingTable n (0 : ProfileFamily r) := fun _ => is_decreasing_profile_zero2

private theorem additive_listTableSum {ι : Type} (F : ProfileFamily r → ℝ) (h0 : F 0 = 0)
    (hAddRelation : ∀ b b' : ProfileFamily r, IsDecreasingTable n b → IsDecreasingTable n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p) :
    F (listTableSum l c U) = (l.map fun k => F (windowProfileFamily2 (c k) (U k))).sum := by
  induction l with
  | nil => simp [listTableSum, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, IsTruncatedAntitone n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have hSubsetWindow : ∀ k' ∈ l, U k' ⊆ admissibleWindow p := fun k' hk' => hUI k' (by simp [hk'])
    rw [listTableSum_cons, hAddRelation _ _ (isDecreasingTable_restrict (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (isDecreasingTable_listTableSum l hc' hU' hSubsetWindow), ih hc' hU' hSubsetWindow]
    simp

private theorem tableGram_add_right {a b b' : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) (hb' : IsDecreasingTable n b') :
    tableGram p n a (b + b') = tableGram p n a b + tableGram p n a b' := by
  unfold tableGram ZeroEstimates.Cone.blockMinGram
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, cutOut_add2]
  exact logInner_add_right3 (ZeroEstimates.Cone.isWindowWeight_cut (hb i) j).1 (ZeroEstimates.Cone.isWindowWeight_cut (hb' i) j).1
    (ZeroEstimates.Cone.isWindowWeight_cut (ha i) j).1

private theorem tableGram_add_left {a b b' : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) (hb' : IsDecreasingTable n b') :
    tableGram p n (b + b') a = tableGram p n b a + tableGram p n b' a := by
  unfold tableGram ZeroEstimates.Cone.blockMinGram
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, cutOut_add2]
  exact logInner_add_left2 (ZeroEstimates.Cone.isWindowWeight_cut (hb i) j).1 (ZeroEstimates.Cone.isWindowWeight_cut (hb' i) j).1
    (ZeroEstimates.Cone.isWindowWeight_cut (ha i) j).1

private theorem cellDim_add {b b' : ProfileFamily r} (hb : IsDecreasingTable n b) (hb' : IsDecreasingTable n b') :
    hCellDim p n (b + b') = hCellDim p n b + hCellDim p n b' := by
  unfold hCellDim ZeroEstimates.Cone.mass2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, cutOut_add2]
  exact logIntegral_add (ZeroEstimates.Cone.isWindowWeight_cut (hb i) j).1 (ZeroEstimates.Cone.isWindowWeight_cut (hb' i) j).1

private theorem isAdmissibleWeight_cutOut_toNNReal : isAdmissibleWeight p (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator ZeroEstimates.Cone.measurableSet_admissibleWindow, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem rhoEnergy_add {b b' : ProfileFamily r} (hb : IsDecreasingTable n b) (hb' : IsDecreasingTable n b') :
    rhoWeightedEnergy p n (b + b') = rhoWeightedEnergy p n b + rhoWeightedEnergy p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p ((b + b') i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (b i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (b' i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, cutOut_add2]
    exact logInner_add_left2 (ZeroEstimates.Cone.isWindowWeight_cut (hb i) j).1 (ZeroEstimates.Cone.isWindowWeight_cut (hb' i) j).1 isAdmissibleWeight_cutOut_toNNReal
  simp only [rhoWeightedEnergy, key, mul_add, Finset.sum_add_distrib]

theorem shellPoint_listTableSum (hDataZ : Uniform2 Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    (v : IntegralProjectivePoint) :
    nodeShellPoint S n (listTableSum l c U) Z v = (l.map fun k => nodeShellPoint S n (windowProfileFamily2 (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := windowTerm_smul S (decreasing_profiles_zero (n := n) (r := r)) 0 hDataZ v
    rw [_root_.smul_zero, MetricCone.zero_smul2] at h0
    have e : listTableSum ([] : List ι) c U = 0 := by simp [listTableSum]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, IsTruncatedAntitone n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have hSubsetWindow : ∀ k' ∈ l, U k' ⊆ admissibleWindow p := fun k' hk' => hUI k' (by simp [hk'])
    rw [listTableSum_cons, nodeShellPoint_add S (isDecreasingTable_restrict (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (isDecreasingTable_listTableSum l hc' hU' hSubsetWindow) hDataZ v, ih hc' hU' hSubsetWindow]
    simp

theorem tableGram_disjoint_eq_zero {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    tableGram p n (windowProfileFamily2 c U) (windowProfileFamily2 d U') = 0 := by
  unfold tableGram ZeroEstimates.Cone.blockMinGram
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → ZeroEstimates.cut2 p (e • AuxiliaryTheory.CoordinateModels.indicatorWeight V) μ = 0 := by
    intro e V μ hV
    simp [ZeroEstimates.cut2, Set.indicator_apply, AuxiliaryTheory.CoordinateModels.indicatorWeight, hV]
  unfold logInner
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [windowProfileFamily2, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem tableGram_listTableSum_right {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    {a : ProfileFamily r} (ha : IsDecreasingTable n a) :
    tableGram p n a (listTableSum l c U) = (l.map fun k => tableGram p n a (windowProfileFamily2 (c k) (U k))).sum := by
  exact additive_listTableSum (fun b => tableGram p n a b)
    (by simp [tableGram, ZeroEstimates.Cone.blockMinGram, logInner, ZeroEstimates.cut2])
    (fun b b' hb hb' => tableGram_add_right ha hb hb') l hc hU hUI

theorem tableGram_listTableSum_left {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    {a : ProfileFamily r} (ha : IsDecreasingTable n a) :
    tableGram p n (listTableSum l c U) a = (l.map fun k => tableGram p n (windowProfileFamily2 (c k) (U k)) a).sum := by
  exact additive_listTableSum (fun b => tableGram p n b a)
    (by simp [tableGram, ZeroEstimates.Cone.blockMinGram, logInner, ZeroEstimates.cut2])
    (fun b b' hb hb' => tableGram_add_left ha hb hb') l hc hU hUI

theorem listTableSum_comp_rev {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    listTableSum l c U ∘ Fin.rev = listTableSum l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [listTableSum]
  | cons k l ih =>
    rw [listTableSum_cons, listTableSum_cons, ← ih]
    rfl

theorem cellDim_listTableSum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p) :
    hCellDim p n (listTableSum l c U) = (l.map fun k => hCellDim p n (windowProfileFamily2 (c k) (U k))).sum := by
  exact additive_listTableSum (fun b => hCellDim p n b) (by simp [hCellDim, ZeroEstimates.Cone.mass2, logIntegral, ZeroEstimates.cut2])
    (fun b b' hb hb' => cellDim_add hb hb') l hc hU hUI

theorem rhoEnergy_listTableSum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p) :
    rhoWeightedEnergy p n (listTableSum l c U) = (l.map fun k => rhoWeightedEnergy p n (windowProfileFamily2 (c k) (U k))).sum := by
  exact additive_listTableSum (fun b => rhoWeightedEnergy p n b) (by simp [rhoWeightedEnergy, logInner, ZeroEstimates.cut2])
    (fun b b' hb hb' => rhoEnergy_add hb hb') l hc hU hUI

theorem isInterlaced_restrict_specialized {a : ProfileFamily r} (ha : isInterlaced p a) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) (U : Set ℝ) :
    isInterlaced p (windowProfileFamily2 (normalizedProfileAt a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν ≤ a i.castSucc j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν ≤ a i.succ j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν
    gcongr

theorem isModuliDominated_restrict_specialized {a : ProfileFamily r} (ha : isModuliDominated p a) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) (U : Set ℝ) :
    isModuliDominated p (windowProfileFamily2 (normalizedProfileAt a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν ≤ a i.castSucc j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν
  gcongr

theorem isGapBounded_restrict_specialized {a : ProfileFamily r} {μ : ℝ} (hμ : μ ∈ admissibleWindow p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    isGapBounded p (indicatorWeight U) (windowProfileFamily2 (normalizedProfileAt a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν ≤
    a i.succ j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν + AuxiliaryTheory.CoordinateModels.indicatorWeight U ν
  calc a i.castSucc j μ / μ.toNNReal * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * AuxiliaryTheory.CoordinateModels.indicatorWeight U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
