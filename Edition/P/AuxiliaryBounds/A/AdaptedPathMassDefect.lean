/- Reading edition
Under an adapted path distance identity and independence, shows the section mass defect
vanishes for centered independent inputs and that adding an adapted point raises the
pairing by its Gram value.
-/

module

public import P.AuxiliaryBounds.S.SectionMassDefectPairingBounds
public import P.AuxiliaryBounds.C.ConeAdaptedImageIsometry
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.A.AdaptedPathPairingNonpositivity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {A : ArithmeticModel} {Γ Δ : Type}

theorem sectionMassDefect_eq_zero (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Indep Z Z')
    {p : PartitionPath CoordSlot} (hp : p.IsFinitelyAdapted) (hu : Invariant2 Z (A.F p)) {x : A.M.F} (hx : Invariant2 Z' x) (hx0 : x.mean2 = 0) :
    sectionMassDefect (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).mean2 = 0 := (A.toEquivariantModel.degree_norm_embed hp).1
  have hip : pairing2 (A.F p) x = 0 := gram_eq_zero_of_indep hDataZ (polar_of_adapted_path hp) hu hx
  have hnn := section_mass_defect_nonneg (A.pl ℓ) hu0 hx0
  have hb := pairing_nonpos_of_indep hI ℓ hDataZ hp hu hx hx0
  unfold sectionMassDefect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem pairing_add_gram_le (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Indep Z Z')
    {p : PartitionPath CoordSlot} (hp : p.IsFinitelyAdapted) (hu : Invariant2 Z (A.F p)) {x : A.M.F} (hx : Invariant2 Z' x) (hx0 : x.mean2 = 0)
    {y : A.M.F} (hy : y.mean2 = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 x) + pairing2 y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).nu2 (x ⊞₂ A.F p)) := by
  have hd := sectionMassDefect_eq_zero hI ℓ hDataZ hp hu hx hx0
  have h := pairing_box_lower_bound_of_defect (A.pl ℓ) hy hx0 (A.toEquivariantModel.degree_norm_embed hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end ZeroEstimates
