/- Reading edition
Under a band approximant hypothesis, gives a lower Gram bound for weighted residue
mixtures against the reduced section and an upper bound of order T^(-9)√T after a
transvection of one coordinate.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.AuxiliaryBounds.R.ResidueLiftGramLowerBound
public import P.AuxiliaryBounds.P.PrimePowerTransvectionIndependence
public import P.AuxiliaryBounds.S.SingleCoordinateLiftGramSign
public import P.AuxiliaryBounds.F.FixedPolarAndOrthogonalSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_lower_bound_mixture (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsAdmissibleExtension N), (∀ α, K.IsAdmissibleModulus4 (N α)) →
    ∀ coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α), Uniform2 (fun o α => coordFamily2 α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - sc.T ^ (-4 : ℤ)) ≤
        pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (coordFamily2 α)) t) := by
  obtain ⟨c₁, h₁⟩ := LiftUpdateGram.gram_residue_lift_ge_band_weight hH
  refine ⟨c₁, fun c hc cF w sc g cardBound σ p κ _ _ K N _ hN hNValid coordFamily2 hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g cardBound σ p κ K N hN hNValid coordFamily2 hU
  calc ∑ α, (t α : ℝ) * (totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (partitionValue (w.A.res p.1.P) (residueLiftMap p (coordFamily2 α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, pairing2 (t α • partitionValue (w.A.res p.1.P) (residueLiftMap p (coordFamily2 α))) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [inner_smul_left2, inner_comm]
    _ ≤ pairing2 (coneSum Finset.univ fun α => t α • partitionValue (w.A.res p.1.P) (residueLiftMap p (coordFamily2 α)))
          (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) :=
        ZeroEstimates.Cone.PiecewiseExcess.sum_gram_le_gram_boxSum2 _ _ _
    _ = pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (coordFamily2 α)) t) := by
        rw [inner_comm]; rfl

theorem gram_upper_bound_after_transvection (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsAdmissibleExtension N), (∀ α, K.IsAdmissibleModulus4 (N α)) →
    ∀ (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (extraModulus2 : ℕ) [NeZero extraModulus2] (X : SampleDomain → ResidueVector w.D (N α₀))
      (Y : SampleDomain → ResidueVector w.D extraModulus2), K.IsAdmissibleModulus4 extraModulus2 → extraModulus2 * K.Γ ≤ N α₀ →
      Uniform2 (fun o => ((fun α : {α // α ≠ α₀} => coordFamily2 α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      coordFamily2 α₀ = w.shiftByIntegralVector 1 X (fun o => u * w.galoisIntegerLift 1 Y o) →
      pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) (partitionValue (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := exists_indep_coordinate_replacement hH
  obtain ⟨c₃, hCThree⟩ := LiftUpdateGram.gram_update_lift_nonpos hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g cardBound σ p κ _ _ K α₀ N _ hN hNValid coordFamily2 extraModulus2 _ X Y hSmooth _ hU u hu _ hFormula => ?_⟩
  obtain ⟨hUData, hIndependence⟩ := LiftUpdateGram.transvection_nondegenerate_and_indep K α₀ N hNValid coordFamily2 extraModulus2 X Y hSmooth hU u hu hFormula
  have hXY : Uniform2 (fun o => (X o, Y o)) := Uniform2.snd hU
  have hXNondegenerate : Uniform2 X := Uniform2.of_pair_left hXY
  have hRestNondegenerate : Uniform2 (fun o => fun α : {α // α ≠ α₀} => coordFamily2 α o) := Uniform2.of_pair_left hU
  have hRestIndepX : Indep (fun o => fun α : {α // α ≠ α₀} => coordFamily2 α o) X :=
    (Uniform2.linear_independent_of_cover hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, hLZero, -, hLZeroSpec, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g cardBound σ p κ K α₀ N hN hNValid coordFamily2 hUData X hXNondegenerate.1 hIndependence
  have h0 := hCThree c (le_of_max_le_right hc) cF w sc g cardBound σ p κ K α₀ N hN hNValid coordFamily2 X hXNondegenerate hRestNondegenerate hRestIndepX L₀ hLZero hLZeroSpec
  set y := w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)
  set y' := w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α₀ L₀))
  set F := partitionValue (w.A.res p.1.P) X
  have hNormFLeSqrtT : norm2 F ≤ √sc.T := by
    have h1 : norm2 F ^ 2 = Real.log (Fintype.card (ResidueVector w.D (N α₀))) := by
      rw [normFromZero_partitionElement_sq hXNondegenerate.1, hXNondegenerate.H]
    have h2 : Real.log (Fintype.card (ResidueVector w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (hNValid α₀).2.2.2
      have : cardBound ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.cardBound_ge_hundred]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (normOf_nonneg F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : pairing2 F y - pairing2 F y' ≤ norm2 F * dist y y' := inner_sub_le_norm_mul_dist F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [inner_comm F y, inner_comm F y'] at hsub
  calc pairing2 y F ≤ pairing2 y' F + norm2 F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul hNormFLeSqrtT hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end ZeroEstimates.Field.Quantitative2.LowerBound
