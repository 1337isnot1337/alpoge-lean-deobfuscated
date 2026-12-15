/- Reading edition
Shows that two sums of cone elements have nonnegative Gram pairing when their decreasing
profiles use residue approximations to Galois conjugates.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.ZeroEstimates.P.ProjectiveDigitSupportApproximation
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.D.DenseCorePushforwardTransport
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatheredPairPrimeDistance.ResidueConeGramNonnegativity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_cone_sums_nonneg (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, IsDecreasingProfile n (A i)) (hA' : ∀ i, IsDecreasingProfile n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n')}
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} {ε ε' : ℝ} (hE : w.conjugatesNearResidues P n ε E V) (hRenamed : w.conjugatesNearResidues P n' ε' E' V') :
    0 ≤ pairing2 (coneSum Finset.univ fun i => w.toBase5.cone2 P n (A i) (E i))
      (coneSum Finset.univ fun i => w.toBase5.cone2 P n' (A' i) (E' i)) := by
  classical
  have hEFamilyNondegenerate : Uniform2 fun o i => E i o := hE.1
  have hEPrimeFamilyNondegenerate : Uniform2 fun o i => E' i o := hRenamed.1
  have hEEachNondegenerate : ∀ i, Uniform2 (E i) := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff.mp hEFamilyNondegenerate).1
  have hEPrimeEachNondegenerate : ∀ j, Uniform2 (E' j) := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff.mp hEPrimeFamilyNondegenerate).1
  have single : ∀ i j, 0 ≤ pairing2 (w.toBase5.cone2 P n (A i) (E i)) (w.toBase5.cone2 P n' (A' j) (E' j)) := by
    intro i j
    simp only [ZeroEstimates.Setup2.cone2]
    split_ifs with h
    · rw [((w.toBase5.core P).gram_norm_pushforward _ _).1]
      exact ZeroEstimates.Cone.gram_layered_digit_sum_nonneg _ (hA i) (hEEachNondegenerate i)
        ((ZeroEstimates.Cone.ConeSlice.fixedByStabilizer_layeredDigitSum _ (hA' j) (hEPrimeEachNondegenerate j)).fixed_by_finite_coord_stabilizer (hEPrimeEachNondegenerate j).1)
    · simp
  set u := fun i => w.toBase5.cone2 P n (A i) (E i)
  set v := fun j => w.toBase5.cone2 P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, pairing2 (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, pairing2 (u i) (coneSum Finset.univ v) := Finset.sum_le_sum fun i _ => sum_inner_le_inner_finset_box_sum _ _ _
    _ = ∑ i, pairing2 (coneSum Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => inner_comm _ _
    _ ≤ pairing2 (coneSum Finset.univ v) (coneSum Finset.univ u) := sum_inner_le_inner_finset_box_sum _ _ _
    _ = pairing2 (coneSum Finset.univ u) (coneSum Finset.univ v) := inner_comm _ _

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatheredPairPrimeDistance.ResidueConeGramNonnegativity
