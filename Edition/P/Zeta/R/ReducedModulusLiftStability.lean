/- Reading edition
Proves an inverse-power bound on the reduced-space difference when replacing one modular
summand in a gathered box-sum family by a higher-modulus combination under size-parameter
and cardinality bounds.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.P.PairExtensionNondegeneracyLemmas
public import P.Zeta.R.ReductionCompatibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ReductionLiftStability
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field
open AuxiliaryTheory.PrimeCoordinates.Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduced_modulus_lift_stability : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : GaloisWeightFamily L) (c : ν → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.SizeParams m c₁ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m c₀ (E.P ^ e) → E.SizeParams m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.SizeParams m (c z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ c₁ → E.liftStable m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (c z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero c₁ _ X ⊞₂ E.ℛ.evalOrZero c₀ _ Y ⊞₂ E.combinedOutput c (fun _ => E.P ^ e) T))
        (E.S.reduce2 (E.ℛ.evalOrZero c₁ _ X ⊞₂ E.ℛ.evalOrZero c₀ _ (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.combinedOutput c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr hRLeE hf1 hFAux hCoeff8 hfc hR1 hRBound hWeighted hS0 hS2 hSFour hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hPowRDvdPowE : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hRLeE
  have hPowRDvdProduct : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right hPowRDvdPowE _
  have hres : E.upper_companion r (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) = E.upper_companion r Y := by
    funext o j
    rw [ReductionCompat2.reduce_eq_castHom2 E r hPowRDvdProduct]
    simp only [ZeroDensityData2.liftWithHighMod, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let componentTuple : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → ResidueVector E.w.D (E.P ^ e)) →+ ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × (ν → ResidueVector E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective componentTuple := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have hNondegXYT : Uniform2 (fun o => (X o, Y o, fun z => T z o)) := Uniform2.comp hU (uniform_fibers_surjective_add_hom componentTuple hfp)
  have hXYTCondition : E.jointlyNondegenerate (PairExtension.extendPoints (q := fun _ => E.P ^ e) X Y T) := PairExtension.nondegenerate_extendFamily E X Y T hNondegXYT
  let CombinedHypotheses : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → ResidueVector E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → ResidueVector E.w.D (E.P ^ e))) ≃ (ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → ResidueVector E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : Uniform2 (pair2 (pair2 Y H) CombinedHypotheses) := nondegenerate_comp_equiv hU e₁
  obtain ⟨hYCondition, hR, hI⟩ := nondegenerate_pair_iff.1 h0
  have hrp := ModulusAssembly.nondegenerate_pair_reduce_left2 E r hPowRDvdPowE Y H hYCondition
  have hPairRelation : determinedBy (pair2 (E.upper_companion r Y) H) (pair2 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.upper_companion r Y ω = E.upper_companion r Y ω' := by
      funext j
      rw [ReductionCompat2.reduction_apply_eq_nat_cast, ReductionCompat2.reduction_apply_eq_nat_cast, h1]
    show (E.upper_companion r Y ω, H ω) = (E.upper_companion r Y ω', H ω')
    rw [h3, h2]
  have h1 : Uniform2 (pair2 (pair2 (E.upper_companion r Y) H) CombinedHypotheses) := nondegenerate_pair_iff.2 ⟨hrp, hR, hI.mono hPairRelation (factors_through_self _)⟩
  have h3 := PairExtension.nondegenerate_mixed_radix_lift E hRLeE (E.upper_companion r Y) H X T h1
  have hJ' : E.jointlyNondegenerate (PairExtension.extendPoints (q := fun _ => E.P ^ e) X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    PairExtension.nondegenerate_extendFamily E X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have hCoeffSizeParams2 : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles c₁ c₀ cc i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, hFAux, hfc z]
  have hCoeffSizeParams : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles c₁ c₀ cc i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, hCoeff8, hfc z]
  have hCoeffEstimate : ∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (PairExtension.prependTwoProfiles c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hRBound, hWeighted z]
  have hBaseIndexCondition : ∀ i, E.AdmissibleModulus m r (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have hScaledIndexCondition : ∀ i, E.AdmissibleModulus m r
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hSFour, hS0]
  have hpr : ∀ i, prob (fun o => E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : prob (fun o => E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show prob (fun o => E.upper_companion r X o ≠ E.upper_companion r X o) = 0
        simp [prob]
      · show prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [prob]
      · show prob (fun o => E.upper_companion r (T z) o ≠ E.upper_companion r (T z) o) = 0
        simp [prob]
    rw [h0]
    have := E.sc.tauPos
    linarith
  have key := hM E hE m r (PairExtension.prependTwoProfiles c₁ c₀ cc)
    (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (PairExtension.extendPoints (q := fun _ => E.P ^ e) X Y T)
    (PairExtension.extendPoints (q := fun _ => E.P ^ e) X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (PairExtension.card_le_pow_two_of_fixed_squares E hν) hCoeffSizeParams2 hCoeffSizeParams hCoeffEstimate hBaseIndexCondition hScaledIndexCondition hXYTCondition hJ' hpr
  rw [PairExtension.gather_pair_add_family_eq_extend E m c₁ c₀ cc _ _ _ X Y T hCoeffSizeParams2 hXYTCondition,
    PairExtension.gather_pair_add_family_eq_extend E m c₁ c₀ cc _ _ _ X (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) T hCoeffSizeParams hJ']
  exact key

end ZetaTheory.ZeroDensityData2.ReductionLiftStability

end
