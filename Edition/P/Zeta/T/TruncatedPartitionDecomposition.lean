/- Reading edition
Identifies low-digit and factorization-truncation partition elements, splits the joint
truncation-V-A partition element into a box sum, and builds a flat subcone for any jointly
nondegenerate family of maps.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.F.FlatSubconeAbelSummation
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.L.LocalExpansionHeightDefinitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.TruncPartitionDecomp
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

theorem low_digits_eq_iff_factor_trunc_eq (F : E.DescentStepData) (k : ℕ) (ω ω' : SampleDomain) :
    E.upper_companion k F.X.baseCoord7 ω = E.upper_companion k F.X.baseCoord7 ω' ↔ F.X.upper_companion k ω = F.X.upper_companion k ω' := by
  have hP : F.S.P = E.P := F.hPEq8
  simp only [ZeroDensityData2.upper_companion, Local2.ModularCascade.Construction3.upper_companion, Local2.ModularCascade.castMod, funext_iff, coordReduce,
    Quantitative2.Setup2.galoisIntegerLift, repr_integerLift, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem partition_low_digits_eq_factor_trunc (F : E.DescentStepData) (k : ℕ) : partitionValue E.w.W (E.upper_companion k F.X.baseCoord7) = partitionValue E.w.W (F.X.upper_companion k) :=
  partitionElement_eq_of_refines (fun ω ω' h => (low_digits_eq_iff_factor_trunc_eq F k ω ω').2 h) (fun ω ω' h => (low_digits_eq_iff_factor_trunc_eq F k ω ω').1 h)

theorem partition_trunc_V_A_eq_box_sum (F : E.DescentStepData) (j : ℕ) :
    partitionValue E.w.W (fun ω => (F.X.upper_companion (j + 1) ω, F.X.V ω, F.X.A ω)) =
      partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7) ⊞₂ (partitionValue E.w.W F.X.V ⊞₂ partitionValue E.w.W F.X.A) := by
  have hu := F.X.exists_uniform_multiplier_of_lifts
  obtain ⟨-, hTripleNondegenerate, hI⟩ := (nondegenerate_pair_iff (E := F.X.baseCoord7) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (nondegenerate_pair_iff (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 hTripleNondegenerate
  have h1 : AuxiliaryTheory.PrimeCoordinates.Indep (F.X.upper_companion (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [Local2.ModularCascade.Construction3.upper_companion, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : AuxiliaryTheory.PrimeCoordinates.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [partition_low_digits_eq_factor_trunc F (j + 1), ← (partitionElement_pair_of_indep h2).1, ← (partitionElement_pair_of_indep h1).1]

theorem exists_flatSubcone_of_nondegenerate {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ ∀ i, partitionValue E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.isDense _
  obtain ⟨hU, hI⟩ := nondegenerate_family_iff.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := exists_flatSubcone_of_indep (W := E.w.W) hI (x := fun i => partitionValue E.w.W (X i))
    fun i => ⟨polar_partitionElement (hU i).1, partitionElement_fixedByStabilizer (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end ZetaTheory.ZeroDensityData2.DescentStepComparison.TruncPartitionDecomp

end
