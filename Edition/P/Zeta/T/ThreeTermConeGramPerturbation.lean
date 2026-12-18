/- Reading edition
Combines norm subadditivity and Gram perturbation bounds in complete cone metric spaces
with a scale inequality to derive an asymptotic three-term Gram comparison for gathered
profile sums.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.N.NondegenerateFiniteExtension
public import P.Zeta.M.MixedRadixShiftedAssembly
public import P.Zeta.T.TransvectedGatherGramBound
public import P.Zeta.T.ThreeTermHigherModulusGramBound
public import P.Zeta.R.ReducedModulusLiftStability
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ThreeTermGramBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_box_le_add {R : Type*} [MetricSpace R] [MetricCone R] [CompleteCATZeroSpace R] (x y : R) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem chain_of_normal {R : Type*} [MetricSpace R] [MetricCone R] [CompleteCATZeroSpace R] (A A'' U B B' bDoublePrime : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : pairing2 A'' B ≤ pairing2 A'' B' + δ) (hB' : dist bDoublePrime B' ≤ δ)
    (hNormALe : norm2 A ≤ N) (secondMod : norm2 B ≤ N) (hMulDiff : norm2 B' ≤ N) :
    pairing2 A U ≤ pairing2 A bDoublePrime + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist A U B)).2
  have f2 := (abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist B A A'')).2
  have hInnerBDiffAUpper := (abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist B' A'' A)).2
  have hInnerADiffBUpper := (abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist A B' bDoublePrime)).2
  rw [MetricCone.inner_comm B A, MetricCone.inner_comm B A''] at f2
  rw [MetricCone.inner_comm B' A'', MetricCone.inner_comm B' A] at hInnerBDiffAUpper
  have g1 : norm2 A * dist U B ≤ N * δ := mul_le_mul hNormALe hU dist_nonneg ((MetricCone.normOf_nonneg A).trans hNormALe)
  have g2 : norm2 B * dist A A'' ≤ N * δ := mul_le_mul secondMod hA dist_nonneg ((MetricCone.normOf_nonneg B).trans secondMod)
  have hNormBDistALeNDelta : norm2 B' * dist A'' A ≤ N * δ :=
    mul_le_mul hMulDiff (by rw [dist_comm]; exact hA) dist_nonneg ((MetricCone.normOf_nonneg B').trans hMulDiff)
  have hNormADistBLeNDelta : norm2 A * dist B' bDoublePrime ≤ N * δ :=
    mul_le_mul hNormALe (by rw [dist_comm]; exact hB') dist_nonneg ((MetricCone.normOf_nonneg A).trans hNormALe)
  linarith

theorem graded_piece_map_le {Z : ℝ} (hDataZ : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have hZPowSplit : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [hZPowSplit]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have hNeZero := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem gathered_pairing_comparison : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : GaloisWeightFamily L) (a b : ν → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (T : ν → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m a₁ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m a₀ (E.P ^ e) → E.SizeParams m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.SizeParams m (a z) (E.P ^ e)) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ a₁ → E.liftStable m r (E.Z ^ k')⁻¹ a₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₀ →
      E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, fun z => T z ω)) →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ Y ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T))
               (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤
        pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ Y ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₀ _ X ⊞₂ E.ℛ.evalOrZero s₁ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := ReductionLiftStability.reduced_modulus_lift_stability (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := ThreeTermModulusSwap.restrictedStabilizer (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := norm_gather_sq_le (L := L)
  obtain ⟨tailConstant, hTailEstimate⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + tailConstant, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr hTailBound hs hAOne hAZero hAPair hSOne2 hSZeroData fs₁ hSZero4 hSPair fa fb
    hLeftIn hBaseLeft2 rs₀ rs₁ hMemLeft4 hMemRight4 hSideData hChannel hChannelAux2 hU
  have hEFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hESecond : E.withinBounds c₂ := hE.mono (by omega)
  have hBoundsThree : E.withinBounds c₃ := hE.mono (by omega)
  have hWithinFourthBound : E.withinBounds c₄ := hE.mono (by omega)
  have hBoundsAux : E.withinBounds tailConstant := hE.mono (by omega)
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) ≤ E.Z := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeZ (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeZ (le_max_right _ _))
  have m₁ : ∀ s, E.liftStable m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.liftStable m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => liftStable.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.liftStable m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.liftStable m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => liftStable.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have hHSpec := PairTransvection.nondegenerate_reorder_quad hH
  have hTransformedFamily := ShiftedAssembly.nondegenerate_add_assembled E r e X Y H T hTailBound hHSpec
  have hUV : Uniform2 (fun ω => (X ω, E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := Locality.nondegenerate_comp_equiv hTransformedFamily
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → ResidueVector E.w.D (E.P ^ e)) ≃
          ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → ResidueVector E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [ZeroDensityData2.addLiftedResidues]
  have hXNondeg : Uniform2 X := Locality.nondegenerate_fst_of_pair (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have hYTNondeg := Locality.nondegenerate_snd_of_pair (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have hYNondeg : Uniform2 Y := Locality.nondegenerate_fst_of_pair (E' := fun ω (z : ν) => T z ω) hYTNondeg
  have hTNondeg : ∀ z, Uniform2 (T z) := (nondegenerate_family_iff.1 (Locality.nondegenerate_snd_of_pair (E := Y) (E' := fun ω (z : ν) => T z ω) hYTNondeg)).1
  have hNondegConstructed : Uniform2 (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) :=
    Locality.nondegenerate_fst_of_pair (E' := fun ω (z : ν) => T z ω)
      (Locality.nondegenerate_snd_of_pair (E := X) (E' := fun ω => (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have hTransformedXNondeg : Uniform2 (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    Locality.nondegenerate_fst_of_pair (E' := fun ω (z : ν) => T z ω) (Locality.nondegenerate_snd_of_pair (E := X) hTransformedFamily)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : GaloisWeightFamily L) (W : SampleDomain → ResidueVector E.w.D q), E.SizeParams m s q → Uniform2 W →
      norm2 (E.ℛ.evalOrZero s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) hZPos two_ne_zero).1 (hN1 E hWithinFourthBound m q s W hf hw)
  have hThreeNormEstimate : ∀ x₁ x₂ x₃ : E.w.W.M.F, norm2 x₁ ≤ E.Z → norm2 x₂ ≤ E.Z → norm2 x₃ ≤ E.Z ^ (κ + 1) →
      norm2 (E.S.reduce2 (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : norm2 (E.S.reduce2 (x₁ ⊞₂ x₂ ⊞₂ x₃)) = norm2 (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.degree_reduce _).2
    rw [hn]
    have := norm_box_le_add (x₁ ⊞₂ x₂) x₃
    have := norm_box_le_add x₁ x₂
    linarith
  have hNBoundA := hTailEstimate E hBoundsAux m a (fun _ => E.P ^ e) T hν fa hTNondeg
  have hNBoundB := hTailEstimate E hBoundsAux m b (fun _ => E.P ^ e) T hν fb hTNondeg
  have hd : dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
      (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂
        E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E hEFirst m r e s₀ s₁ b X Y H T hν hr hTailBound hs hSOne2 hSZeroData hSZero4 hSPair fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (hMemRight4 z)) hSideData hChannelAux2 hHSpec).1
  have hA := hR E hESecond m r e a₁ a₀ a X Y H T hν hr hTailBound hAOne hAZero hAPair fa (m₂ _ hLeftIn) (m₂ _ hBaseLeft2)
    (fun z => m₂ _ (hMemLeft4 z)) hSideData hChannel hChannelAux2 hHSpec
  have hB := hR E hESecond m r e s₀ s₁ b X Y H T hν hr hTailBound hSZeroData fs₁ hSPair fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (hMemRight4 z)) hSideData hChannel hChannelAux2 hHSpec
  have hKApplied := hK E hBoundsThree m r e a₁ a₀ s₁ s₀ a b X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr hTailBound hAOne hAPair
    hSPair hSZeroData fa fb hSideData hChannel hChannelAux2 hUV
  rw [box_comm (E.ℛ.evalOrZero s₁ _ (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.evalOrZero s₀ _ X)] at hKApplied
  have key := chain_of_normal _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA hKApplied hB
    (hThreeNormEstimate _ _ _ (n1 _ _ _ hAOne hXNondeg) (n1 _ _ _ hAZero hYNondeg) hNBoundA)
    (hThreeNormEstimate _ _ _ (n1 _ _ _ hSPair hTransformedXNondeg) (n1 _ _ _ hSZeroData hXNondeg) hNBoundB)
    (hThreeNormEstimate _ _ _ (n1 _ _ _ hSZeroData hXNondeg) (n1 _ _ _ hSPair hNondegConstructed) hNBoundB)
  have := graded_piece_map_le hDataZ k κ
  linarith

end ZetaTheory.ZeroDensityData2.ThreeTermGramBound

end
