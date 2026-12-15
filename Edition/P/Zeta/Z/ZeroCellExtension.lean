/- Reading edition
Shows adding zero-profile coordinates to a local product expansion costs at most their
count over the square root of the scale, using box-sum distance bounds and vanishing
energy.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.C.CoordinateSplitDomination
public import P.Zeta.P.PathApproximationStability
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction

def ZeroCellExtension : Prop :=
  ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → WeightSystem} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, PrimePowerApproximation.isAdmissible2 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : CellStableFamily w sc q ((P (d (Sum.inr b))).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ) →
    HasLocalProductExpansion w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (HasLocalProductExpansion w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem dist_boxSum_le_sum2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem crossEnergy_zero_profile {P : WeightSystem} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    crossEnergy n (P.toBoundedStep h η) (P.toBoundedStep h η) = 0 := by
  have hs : P.toBoundedStep h η = fun _ _ => 0 := by
    funext j μ
    simp [WeightSystem.toBoundedStep, hP]
  simp [hs, crossEnergy]

theorem zero_profile_norm_small {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {P : WeightSystem} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : CellStableFamily w sc q (P.toBoundedStep h η)} (hζ : PrimePowerApproximation.CellApproximationBounds ζ) (X : SampleDomain → ZMod q)
    (hX : Uniform2 X) : norm2 (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.norm_sq_eq_weighted_step_sum X hX
  rw [crossEnergy_zero_profile hP, sub_zero] at h1
  have h2 : norm2 (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc norm2 (ζ.Y X) ≤ |norm2 (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem zeroCellExtension_holds : ZeroCellExtension := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => CellStableFamily w sc q ((P α).toBoundedStep h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := PrimePowerApproximation.pullbackLeft d.symm st.y, rat := pathApprox_comap _ st.rat, controlled_approx_of_same_point := ?_ }⟩
  intro X hX
  obtain ⟨hFamilyFst, hFamilySnd⟩ := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (fun o => X o α) (x α) :=
    fun α => ⟨polar_of_firstMoment_eq_zero ((ζ α).mean _ (hFamilyFst α)), (ζ α).fix _ (hFamilyFst α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_flatSubcone_of_indep hFamilySnd hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have hX0Mem : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : coneSum Finset.univ x0 = coneSum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.cone_sum_eq_of_inner_sum_eq hX0Mem (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, inner_zero_right2]
  let X' : SampleDomain → Box fun _ : σ' => q := fun o => (PrimePowerApproximation.splitResidueEquiv d.symm (fun _ => q) (X o)).1
  have hX' : Uniform2 X' := nondegenerate_comp_balanced (PrimePowerApproximation.balanced_splitResidue_fst d.symm) X hX
  have hStackSpec := st.controlled_approx_of_same_point X' hX'
  have hStackY : (StructuralData.stack fun a => (st.ζ a).toStructuralData).Y X' = coneSum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show coneSum _ _ = _
    refine finsetBoxSum_congr fun a _ => ?_
    simp only [x, hζ]
    rfl
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hDistLe : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := zero_profile_norm_small (hP0 b) (good (d (Sum.inr b))) _ (hFamilyFst (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => hDistLe b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (coneSum Finset.univ x) ≤ _
  rw [hStackY] at hStackSpec
  calc dist (st.y.Y X') (coneSum Finset.univ x)
      ≤ dist (st.y.Y X') (coneSum Finset.univ x0) + dist (coneSum Finset.univ x0) (coneSum Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((dist_boxSum_le_sum2 _ _ _).trans hsum)
        rw [e1]
        exact hStackSpec
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
