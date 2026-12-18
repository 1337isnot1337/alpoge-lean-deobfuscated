/- Reading edition
Defines local points and full and truncated zero-mass choices, splitting the support into
large primes and the special prime, with disjointness, union, membership, and sum transfer
lemmas. Shared names such as `localPoint2`, `volume3`, `chain2`, `Support2`, `bound5` and
`ZeroDensityData2` carry suffixes with no meaning here.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowParameter bound5 upperExponent : ℕ}

namespace RefinedSetup

variable (R : RefinedSetup Support2 K₀ Q cH windowParameter bound5 upperExponent) (v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L)
  (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q')

open Classical in
def localPoint2 (p : Place2 L) : (R.chain2 p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.chain2 p).nu2 (R.boxWithWeightedPartition p hp (v ⟨p, hp⟩) X blockPoints) else (R.chain2 p).nu2 (R.hPart2 X blockPoints)
  else ImportedChain.o

theorem volume_localPoint_eq_zero (p : Place2 L) : (R.chain2 p).volume3 (R.localPoint2 v X blockPoints p) = 0 := by
  unfold localPoint2
  split_ifs
  · exact ((R.chain2 p).stageFactor.center_properties _ (R.hPart2 X blockPoints)).2.1
  · exact ((R.chain2 p).stageFactor.center_properties _ (R.hPart2 X blockPoints)).2.1
  · exact (R.chain2 p).stageFactor.height_origin

def fullChoice : ZeroMassChoice R.chain2 where
  supp := R.supp
  n := R.localPoint2 v X blockPoints
  volume3 := R.volume_localPoint_eq_zero v X blockPoints

open Classical in
def truncatedChoice : ZeroMassChoice R.chain2 where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then ImportedChain.o else R.localPoint2 v X blockPoints p
  volume3 := fun p => by
    split_ifs
    · exact (R.chain2 p).stageFactor.height_origin
    · exact R.volume_localPoint_eq_zero v X blockPoints p

theorem localPoint_of_large (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.localPoint2 v X blockPoints p.1 = (R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
  unfold localPoint2
  rw [dif_pos p.2, if_pos hp]

theorem localPoint_of_eq_special (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.localPoint2 v X blockPoints p.1 = (R.chain2 p.1).nu2 (R.hPart2 X blockPoints) := by
  have hQ := R.hQK0
  unfold localPoint2
  rw [dif_pos p.2, if_neg (by omega)]

theorem truncatedChoice_large {p : Place2 L} (hp : p ∈ R.largePrimeSupport) : (R.truncatedChoice v X blockPoints).n p = ImportedChain.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [truncatedChoice, if_pos h]

theorem truncatedChoice_atSpecial {p : Place2 L} (hp : p ∈ R.suppAtQ) : (R.truncatedChoice v X blockPoints).n p = (R.fullChoice v X blockPoints).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.hQK0
  simp only [truncatedChoice, fullChoice, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem large_union_atSpecial_eq_supp : R.largePrimeSupport ∪ R.suppAtQ = R.supp := by
  ext p
  simp only [largePrimeSupport, suppAtQ, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem disjoint_large_atSpecial : Disjoint R.largePrimeSupport R.suppAtQ := by
  have hQ := R.hQK0
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem sum_attached_large_prime_support (f : Place2 L → ℝ) : ∑ p ∈ R.attachedLargePrimeSupport, f p.1 = ∑ p ∈ R.largePrimeSupport, f p := by
  unfold attachedLargePrimeSupport largePrimeSupport
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem sum_attachedAtSpecial_eq (f : Place2 L → ℝ) : ∑ p ∈ R.attachedSuppAtQ, f p.1 = ∑ p ∈ R.suppAtQ, f p := by
  unfold attachedSuppAtQ suppAtQ
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem lt_of_mem_attachedLarge {p : R.supp} (hp : p ∈ R.attachedLargePrimeSupport) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem eq_of_mem_attachedAtSpecial {p : R.supp} (hp : p ∈ R.attachedSuppAtQ) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end RefinedSetup

end ZetaTheory
