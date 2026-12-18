/- Reading edition
Proves a mixed-radix value decomposition for the initial coordinate of a descent step and
derives an inverse-power upper bound on the transferred Gram pairing between the step
element and the partition element under stability. For every k there are k' and c such that
the pairing is at most (Z^k)⁻¹. The archive name baseCoord7 is the remainder digit below Ω,
with V as the quotient digit. Uniform2 means uniform fibres. The names weight3, reduce2 and
pairing2 are archive names, not counts.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.G.GramBoundAgainstStabilizerFixedElements
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.D.DescentStepMomentAndNormBounds
public import P.PrimeCoordinates.I.IndependentFlatConeBoxSums
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2.StepOrthogonality
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem step_zero_val_decomp (E : ZeroDensityData2 L) (F : E.DescentStepData) (o : SampleDomain) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.baseCoord7 o c).val := by
  have hValLtOmega : (F.X.baseCoord7 o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.totalVGram := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.baseCoord7 o c).val < F.S.N 0 := by
    rw [Local2.ModularCascade.ScaleConditions.level_zero_eq]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.baseCoord7 o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [Local2.ModularCascade.Construction3.X, Local2.ModularCascade.Construction3.baseVal3, Local2.ModularCascade.Construction3.T,
      Local2.ModularCascade.alternatingSign]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem transferred_gram_le_inv_pow : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      pairing2 (E.S.reduce2 F.B) (E.S.reduce2 (partitionValue E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := ZetaTheory.ZeroDensityData2.gram_le_of_fixed_and_approx_reduction (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := ZetaTheory.ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) 6
  obtain ⟨c₃, h₃⟩ := step_moment_norm_gram_bounds (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have hWithinBoundsLeft : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinSecondBound : E.withinBounds c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinThirdBound : E.withinBounds c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E hWithinThirdBound F
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hPairRemainderVNondegenerate : Uniform2 (pair2 F.X.baseCoord7 F.X.V) := by
    let f : ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact Uniform2.comp F.X.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  have hV : Uniform2 F.X.V := (nondegenerate_pair_iff.mp hPairRemainderVNondegenerate).2.1
  have hNondegX : Uniform2 (F.X.X 0) := by
    have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → ResidueVector E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+
        ResidueVector E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact Uniform2.comp h (uniform_fibers_surjective_add_hom g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold Local2.ModularCascade.ScaleConditions.Ω
    rw [F.hPEq8, F.r_eq]
    exact dvd_mul_right _ _
  have hOmegaCastZero : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.upper_companion F.r (F.X.X 0) o = E.upper_companion F.r F.X.baseCoord7 o := fun o => by
    funext j
    rw [ModulusAssembly.upper_companion_eq, ModulusAssembly.upper_companion_eq, step_zero_val_decomp E F o j]
    push_cast
    rw [hOmegaCastZero, zero_mul, zero_add]
  have hPairNondeg : Uniform2 (fun ω => ((fun _ : Unit => E.upper_companion F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : Uniform2 (pair2 (E.upper_companion F.r F.X.baseCoord7) F.X.V) :=
      ModulusAssembly.nondegenerate_pair_reduce_left2 E F.r hdvd F.X.baseCoord7 F.X.V hPairRemainderVNondegenerate
    let f : ResidueVector E.w.D (E.P ^ F.r) × ResidueVector E.w.D F.S.totalVGram →+ (Unit → ResidueVector E.w.D (E.P ^ F.r)) × ResidueVector E.w.D F.S.totalVGram :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.upper_companion F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (pair2 (E.upper_companion F.r F.X.baseCoord7) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact Uniform2.comp h0 (uniform_fibers_surjective_add_hom f hf)
  have hConstXJointlyNondeg : E.jointlyNondegenerate (fun _ : Unit => F.X.X 0) := by
    let g : ResidueVector E.w.D (F.S.N 0) →+ (Unit → ResidueVector E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact Uniform2.comp hNondegX (uniform_fibers_surjective_add_hom g hg)
  have hLogCardCopySumLe : Real.log (Fintype.card (ResidueVector E.w.D F.S.totalVGram)) ≤ E.Z ^ 6 := by
    rw [← norm_partition_sq_eq_log_card E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (normOf_nonneg _) hVn 2
  have hCardUnitLe : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hOneLeZ
  have hT := h₂ E hWithinSecondBound (ν := Unit) (μ := Unit) F.m (fun _ => E.weight3 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => ResidueVector E.w.D F.S.totalVGram) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) hCardUnitLe hCardUnitLe
    (fun _ => F.initialSizeParams) (fun _ => hNondegX) (fun _ => hV) (fun _ => hLogCardCopySumLe) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, MixedLift.finsetBoxSum_singleton, MixedLift.finsetBoxSum_singleton, MetricCone.zero_smul',
    one_smul, MetricCone.zero_box] at hT
  have hVInvariant : Invariant2 F.X.V (partitionValue E.w.W F.X.V) := partitionElement_fixedByStabilizer hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.mLeN) F.hMPrimeLeZ
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ) (le_self_pow₀ hOneLeZ (by norm_num))
  have hNormVLeZSix : norm2 (partitionValue E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
  have hpr : ∀ i : Unit, prob (fun ω => (fun _ : Unit => E.upper_companion F.r (F.X.X 0)) i ω ≠
      E.upper_companion F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.upper_companion F.r (F.X.X 0) ω ≠ E.upper_companion F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show prob (fun ω => E.upper_companion F.r (F.X.X 0) ω ≠ E.upper_companion F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : prob (fun _ : SampleDomain => False) = 0 := by simp [prob]
    rw [hp0]
    exact div_nonneg E.sc.tauPos.le (by norm_num)
  have h := h₁ E hWithinBoundsLeft (ν := Unit) F.m F.r (fun _ => E.weight3 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.upper_companion F.r (F.X.X 0)) F.X.V (partitionValue E.w.W F.X.V) hCardUnitLe hm hr (fun _ => F.initialSizeParams) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) hConstXJointlyNondeg hPairNondeg hpr hT hNormVLeZSix hVInvariant
  have hs : E.combinedOutput (fun _ : Unit => E.weight3 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold ZeroDensityData2.combinedOutput
    rw [Finset.univ_unique, MixedLift.finsetBoxSum_singleton]
    rfl
  rwa [hs] at h

end ZetaTheory.ZeroDensityData2.DescentStep2.StepOrthogonality

end
