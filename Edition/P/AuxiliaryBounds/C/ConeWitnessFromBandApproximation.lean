/- Reading edition
Shows band indicator profiles are band constant, nondegeneracy survives injective
reindexing, and from band approximants produces cone witnesses with small distance, step
cancellation, nonnegative Gram values and a cubic norm bound.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.T.TransvectionStepForMainHeight
public import P.AuxiliaryBounds.S.SignedDigitFiltrationSteps
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.AuxiliaryBounds.F.FiltrationReductionCompatibility
public import P.AuxiliaryBounds.B.BoxSumNormAndZeroProfileGram
public import P.AuxiliaryBounds.G.GeometricShellIntegralBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConeWitness

theorem bandIndicatorProfile_isBandConstant (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsBandConstant (g.bandIndicatorProfile i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.windowBand i →
      ∀ i', (g.windowBand i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.shells_disjoint hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem nondegenerate_comp_injective2 {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {X : ∀ γ, SampleDomain → ResidueVector D (AlgNumbers γ)} (hX : Uniform2 fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : Uniform2 fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, ResidueVector D (AlgNumbers γ)) →+ (∀ α, ResidueVector D (AlgNumbers (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => ResidueVector D (AlgNumbers γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact Uniform2.comp hX (uniform_fibers_surjective_add_hom f hsurj)

end ConeWitness

open ConeWitness in
theorem exists_cone_witness_of_band_approx (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ (k : RenamingGroup) (expansion3 expansion6 : SignedDigitExpansion), (∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) → (∀ α, rename2 k (W α) = W α) →
      expansion3.Is (fun o α => X (pos α) o) → expansion6.Is (fun o α => W α o) → expansion6.isLocalOffBlock (fun o γ => X γ o) →
      expansion3.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.IsAdmissibleExtension fun α => AlgNumbers (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos fun α => X (pos α))) →
      Filtration2.CancelsOnSteps (expansion6.top (w.A.res p.1.P)) (expansion6.neg2 (w.A.res p.1.P)) u ∧ pairing2 u (expansion6.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ expansion6.top (w.A.res p.1.P))) (u ⊞₂ expansion6.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        Filtration2.CancelsOnSteps (expansion3.top (w.A.res p.1.P)) (expansion3.neg2 (w.A.res p.1.P)) u ∧ (∀ C, IsPartitionMixture w p W C → 0 ≤ pairing2 u C) ∧
        norm2 u ≤ cardBound ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := exists_threshold_transvect_rows_cancels hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 hCancels hInW hBX hWMem hDataAux hFinalBound
    hpos u hu
  have hKProperty := K.cardBound_ge_hundred
  rcases hu with rfl | rfl
  · have hT : k • expansion6.top (w.A.res p.1.P) = expansion6.top (w.A.res p.1.P) := by
      rw [SignedDigitExpansion.Is.top hWMem, smul_partitionElement k hWMem.compare_of_coordinate_dependence]
      congr 1
      funext o α
      exact congrFun (hInW α) o
    refine ⟨(Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (signedDigit_filtration_compatible _ expansion6) 0).2 (by simp), by simp, ?_,
      (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (signedDigit_filtration_compatible _ expansion3) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [zero_box, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.tPowInvPos.le
    · rw [normOf_zero]
      positivity
  · have hPosFamilyNondeg : Uniform2 fun o α => X (pos α) o := nondegenerate_comp_injective2 hG.hNondegenerate hG.inj
    have hEachPosNondeg : ∀ α, Uniform2 (X (pos α)) := fun α => (nondegenerate_family_iff.1 hPosFamilyNondeg).1 α
    obtain ⟨Λ₁, hLambdaOneGood, -⟩ := K.good κ (fun α => AlgNumbers (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.point2 (fun α => X (pos α)) = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos (fun α => X (pos α)) :=
      hLambdaOneGood _ hPosFamilyNondeg
    have hP2 : 2 ≤ underlyingPrime p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ cardBound := by
      have h2 : (2 : ℝ) ≤ underlyingPrime p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ cardBound := K.prime_pow_card_le
    have hPartNormLeCardSq : ∀ α, norm2 (Λ₁.part α (X (pos α))) ≤ cardBound ^ 2 := by
      intro α
      have hs := Λ₁.norm_sq_eq_weighted_step_sum α (X (pos α)) (hEachPosNondeg α)
      have hn := K.hNLogYLeCard
      have hx := normOf_nonneg (Λ₁.part α (X (pos α)))
      have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hCardDSqLe : (Fintype.card w.D : ℝ) ^ 2 ≤ cardBound ^ 2 := pow_le_pow_left₀ hCardDNonneg hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * cardBound ^ 2 * cardBound := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * cardBound := hm
          _ ≤ 2 * cardBound ^ 2 * cardBound := by nlinarith
      have h4 : norm2 (Λ₁.part α (X (pos α))) ^ 2 ≤ (cardBound ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have hUNormLeCardCube : norm2 (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos (fun α => X (pos α))) ≤ cardBound ^ 3 := by
      rw [← e₁]
      calc norm2 (Λ₁.point2 (fun α => X (pos α))) ≤ ∑ α, norm2 (Λ₁.part α (X (pos α))) := by
            unfold Setup2.StructuralData.point2
            exact ZeroProfileEstimates.norm_finset_box_sum_le w _ _
        _ ≤ ∑ _α : κ, cardBound ^ 2 := Finset.sum_le_sum fun α _ => hPartNormLeCardSq α
        _ = Fintype.card κ * cardBound ^ 2 := by simp
        _ ≤ cardBound * cardBound ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = cardBound ^ 3 := by ring
    obtain ⟨Λ', hLambdaPrimeGood, -⟩ := K.good ν AlgNumbers pos hG.inj hpos
    have e' : Λ'.point2 X = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos (fun α => X (pos α)) := hLambdaPrimeGood X hPosFamilyNondeg
    have hOneLePPow : (1 : ℝ) ≤ residuePrimePower p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, IsDecreasingProfile sc.n (interiorBandProfile g (K.iA α) (residuePrimePower p)) ∧ g.IsBandConstant (interiorBandProfile g (K.iA α) (residuePrimePower p)) ∧
        ∀ m μ, interiorBandProfile g (K.iA α) (residuePrimePower p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := interior_band_profile_bounds g (K.iA α) hOneLePPow
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.one_le_n hm)⟩,
        bandIndicatorProfile_isBandConstant g (K.hIndexLeK α), h2⟩
    have h0 : IsDecreasingProfile sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsBandConstant (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have hEachProfile : ∀ i, IsDecreasingProfile sc.n (Setup2.extendProfile pos σ (fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)) i) ∧
        g.IsBandConstant (Setup2.extendProfile pos σ (fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)) i) ∧
        ∀ m μ, Setup2.extendProfile pos σ (fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)) i m μ ≤ 1 := by
      intro i
      unfold Setup2.extendProfile
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : GoodConfiguration K AlgNumbers (Setup2.extendProfile pos σ fun α => interiorBandProfile g (K.iA α) (residuePrimePower p)) Λ' X pos ω W :=
      { hInvPowBound := le_rfl
        contextCondition := ⟨hEachProfile, hG.contextCondition.2⟩
        card := hG.card
        hNondegenerate := hG.hNondegenerate
        hNormSqLeCardPow := by
          rw [e']
          have h3 := normOf_nonneg (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos (fun α => X (pos α)))
          calc norm2 (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (cardBound ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 hUNormLeCardCube 2
            _ = cardBound ^ 6 := by ring
        inj := hG.inj
        nondegeneratePair := hG.nondegeneratePair
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, hFinalConclusion⟩ :=
      hc₀ c hc cF hcF w sc g cardBound σ p κ K ν AlgNumbers _ _ Λ' X pos ω W hG' k expansion3 expansion6 hCancels hInW hBX hWMem hDataAux hFinalBound
    rw [← e']
    refine ⟨h1, h2, h3, h5, hFinalConclusion, ?_⟩
    rw [(ReductionCompatibility3.degree_reduce w.toLocalExpansionData p _).2, e']
    exact hUNormLeCardCube

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
