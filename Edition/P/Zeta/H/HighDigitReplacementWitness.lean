/- Reading edition
Proves that high-digit replacement preserves nondegeneracy and commutes with renaming,
then derives a profile condition from one witness satisfying a row distance bound.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZetaTheory.ZeroDensityData2.ExistenceBounds.HighDigitReplacement
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduce_apply_int_cast (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]

theorem nondegenerate_pair_reduce_left (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (pair2 (E.upper_companion r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let copySumMap : ResidueVector E.w.D E.top →+ ResidueVector E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hCopySumMapSurjective : Function.Surjective copySumMap := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : ResidueVector E.w.D E.top × ResidueVector E.w.D (E.complementModulus r) →+ ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.complementModulus r) :=
    copySumMap.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := hCopySumMapSurjective y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.upper_companion r Y o j = ZMod.cast (Y o j)
  rw [reduce_apply_int_cast, ZMod.cast_eq_val, Int.cast_natCast]

theorem nondegenerate_replace_high_digits (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (E.liftWithHigh r Y H) := by
  have hp := nondegenerate_pair_reduce_left E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.complementModulus r = N →
      Uniform2 (fun o (j : E.w.D) => ((((E.upper_companion r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh (E.upper_companion r Y) H hp).1
  exact key E.top (by simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem exponent_le_of_height_approx_top (E : ZeroDensityData2 L) {m r : ℕ} (hs : E.AdmissibleModulus m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.primeBound
  have hUpsilonSqPos : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ hUpsilonSqPos) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem replace_high_digits_rename (E : ZeroDensityData2 L) (r : ℕ) (g : RenamingGroup) (X : SampleDomain → ResidueVector E.w.D E.top)
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) : E.liftWithHigh r (rename2 g X) (rename2 g H) = rename2 g (E.liftWithHigh r X H) := by
  funext o j
  simp only [ZeroDensityData2.liftWithHigh, reduce_apply_int_cast, rename2, Function.comp]

end ZetaTheory.ZeroDensityData2.ExistenceBounds.HighDigitReplacement

namespace ZetaTheory.ZeroDensityData2.ExistenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem replacement_bound_of_witness : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (δ : ℝ) (a : GaloisWeightFamily L), E.SizeParams m a E.top →
      ∀ (X₀ : SampleDomain → ResidueVector E.w.D E.top) (H₀ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)), Uniform2 (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.restrictedGather a E.top X₀) (E.restrictedGather a E.top (E.liftWithHigh r X₀ H₀)) ≤ δ → E.highDigitStable m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a hMemAll X₀ H₀ hU₀ hd hs X H hU
  have hr := HighDigitReplacement.exponent_le_of_height_approx_top E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := Uniform2.conj_pair (E₀ := X₀) (initialPartner := H₀) (E := X) (E' := H) hU₀ hU
  have haSpec : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hMemAll.1, hMemAll.2.1, E.g, E.width_params_exist, E.hAdmit, hMemAll.2.2.2.1⟩
  have heqv := E.ℛ.eqv haSpec hMemAll.2.2.2.2
  have hXZeroNondegenerate : Uniform2 X₀ := Uniform2.toPaired hU₀
  have hR₀ : Uniform2 (E.liftWithHigh r X₀ H₀) := HighDigitReplacement.nondegenerate_replace_high_digits E r hr X₀ H₀ hU₀
  rw [HighDigitReplacement.replace_high_digits_rename]
  simp only [ZeroDensityData2.restrictedGather] at hd ⊢
  rw [← heqv g X₀ hXZeroNondegenerate, ← heqv g _ hR₀, E.S.reduction_smul_renaming, E.S.reduction_smul_renaming, _root_.dist_smul]
  exact hd

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
