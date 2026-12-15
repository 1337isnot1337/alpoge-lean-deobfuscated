/- Reading edition
Lower-bounds the Busemann function between a single-depth weight level set and the
low-digit weighted sum of a chain profile by a scaled sum of chain profile steps minus an
inverse-power error.
-/

module
public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.Zeta.T.TowerInnerProductLowerBound
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ChainBusemannBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem chainProfile_step_sum_le_busemann (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : SampleDomain → ResidueVector E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.IsSeparatedFamily f n m F Λ → f a τ i ≠ 0 →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.bandWidth * ∑ j ∈ Finset.range (f a τ i), E.chainProfileStep (sumDepths f) (E.frobeniusNormalize (τ, i)) (E.shiftCount i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i (f a τ i))) q X)
          (E.S.nu2 (E.piSuffixProd (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := localPairScore hH k
  obtain ⟨c₂, h₂⟩ := weight_stability_of_level_bound hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI hFamilySpec hAdm hProfileBound hModulusSpec hX => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hIndexAddLtLimit : i + E.m₁ < E.index7 := hI.hSupportIndexBound a τ i hFamilySpec
  have hIndexLtLimit : i < E.index7 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.index7 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hIndexLtLimit⟩
  have hV : E.frobeniusNormalize (τ, i) ∈ E.siteImage := by
    unfold siteImage
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sumDepths f τ' j ≠ 0 → j + E.m₁ < E.index7 := by
    intro τ' j h
    unfold sumDepths at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.hSupportIndexBound b τ' j hb
  have hPLeT : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ hOneLeZ (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have hEntryLeSum : f a τ i ≤ sumDepths f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have hEntryLeF : f a τ i ≤ F := by
    calc f a τ i ≤ sumDepths f τ i := hEntryLeSum
      _ ≤ E.classMass (sumDepths f) (E.frobeniusNormalize (τ, i)) := by
          unfold classMass
          have hPairMemFilter : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.index7).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.frobeniusNormalize x = E.frobeniusNormalize (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDepths f x.1 x.2)
            (fun _ _ => Nat.zero_le _) hPairMemFilter
      _ ≤ F := hI.aggregate_sum_flat_le _
  have hOneLeM : 1 ≤ m := le_trans hI.one_le_n hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.fiber_coordinates_inverse (τ, i) hIndexLtLimit
  set d := f a τ i with hd
  set V := E.frobeniusNormalize (τ, i) with hVDef
  let v : WeightProfile L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have hWeightEqLevelSet : E.weight3 v = E.weightLevelSet (singleDepth τ i d) := by
    funext τ' k μ
    unfold weight3 weightLevelSet singleDepth
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have hLevelIndexLeM : ∀ τ' j, singleDepth τ i d τ' j ≤ m := by
    intro τ' j
    unfold singleDepth
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, singleDepth τ i d τ' j ≤ sumDepths f τ' j := by
    intro τ' j
    unfold singleDepth
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact hEntryLeSum
    · exact Nat.zero_le _
  have hWeightSizeParams : E.SizeParams m (E.weight3 v) q := by
    rw [hWeightEqLevelSet]; exact E.size_params_of_level_bound _ hLevelIndexLeM hOneLeM hI.mLeN hI.m_le_Z hAdm
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hFLeZCube : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.hFLeM
    calc (F : ℝ) ≤ E.Z := this.trans hI.m_le_Z
      _ ≤ E.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
  have hWeightEstimate : E.liftStable m F (E.Z ^ k')⁻¹ (E.weight3 v) :=
    h₂ E hBoundsSecond m F v (singleDepth τ i d) hOneLeM hI.m_le_Z hI.mLeN hFLeZCube hLevelIndexLeM hWeightSizeParams.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun hWeightEqLevelSet τ') j) μ)) (fun V' => (E.fiber_size_mono2 hpc V').trans (hI.aggregate_sum_flat_le V'))
  obtain ⟨hanti, -⟩ := E.fiber_profile_antitone_nonneg (sumDepths f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.betaPos.le (le_trans (by norm_num) hOneLeZ))
  have hCoeffLeBetaZ : ∀ j, E.chainProfile (sumDepths f) V j ≤ E.g.β * E.Z := fun j =>
    (E.family_fiber_profile_le hI hV j).trans (hA ▸ hI.hFLambdaDivPLeA)
  have hCoeffZeroAboveF : ∀ j, F ≤ j → E.chainProfile (sumDepths f) V j = 0 := fun j hj =>
    E.fiber_profile_zero_of_size_le (sumDepths f) hV ((hI.aggregate_sum_flat_le V).trans hj)
  have hValueNeZero : E.chainDepth (sumDepths f) V (E.shiftCount i) ≠ 0 := by
    unfold chainDepth
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hFamilySpec) hEntryLeSum)
  obtain ⟨alpha, hα0, hAlphaWitness⟩ := E.adjusted_profile_properties (sumDepths f) hf hPLeT hV hnum hValueNeZero
  rw [hpo] at hAlphaWitness
  have hc := h₁ E hBoundsFirst m m F q (E.chainProfile (sumDepths f) V) (E.chainProfileStep (sumDepths f) V (E.shiftCount i)) τ i v X hOneLeM
    le_rfl hI.hFLeM hI.m_le_Z hI.mLeN hIndexLtLimit hanti hCoeffLeBetaZ hCoeffZeroAboveF
    (fun j hj => hα0 j ((hI.aggregate_sum_flat_le V).trans hj)) alpha hAlphaWitness hWeightSizeParams hWeightEstimate (E.height_approx_of_strong_double hProfileBound) hModulusSpec hX
  have hsum : ∑ j ∈ Finset.range F, E.chainProfileStep (sumDepths f) V (E.shiftCount i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.chainProfileStep (sumDepths f) V (E.shiftCount i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ hEntryLeF]
    have e1 : ∑ j ∈ Finset.range d, E.chainProfileStep (sumDepths f) V (E.shiftCount i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.chainProfileStep (sumDepths f) V (E.shiftCount i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.chainProfileStep (sumDepths f) V (E.shiftCount i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, hWeightEqLevelSet] at hc
  exact hc

end ZetaTheory.ZeroDensityData2.ChainBusemannBounds

end
