/- Reading edition
Defines the set of centered, bounded, norm-limited elements supported on fresh copy
indices, and a structure packaging approximating families, a selected stable point and the
numeric parameters needed later.
-/

module

public import P.Zeta.F.FreshSupportFixingSymmetry
public import P.Zeta.S.StableRayAdditionEstimate

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def admissibleLocalDirections (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | HasZeroFirstMoment z ∧ IsBoundedStep2 z ∧ norm2 z ≤ r' ∧ ∃ I : Finset CoordSlot, AvoidsZeroDirection I ∧ SupportedOn I z}

structure LocalApproximationData (h : LocalExpansionData L) (p : Place2 L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  pointPairs : ι → h.W.M.F × h.W.M.F
  I₀ : Finset CoordSlot
  supported3 : ∀ i, SupportedOn I₀ (pointPairs i).1 ∧ SupportedOn I₀ (pointPairs i).2
  θ : ℝ
  hThetaPos2 : 0 < θ
  controlled_approx_of_same_point : ∀ i, o + dist (pointPairs i).1 (ℓ i).1 ≤ θ ∧ o + dist (pointPairs i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, norm2 (pointPairs i).1 ≤ ρ ∧ norm2 (pointPairs i).2 ≤ ρ
  s : SumProductState h p
  Y : Finset h.W.M.F
  pairConsistencyIndicator : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (permutingSymmetry h.toExt).φ (pointPairs i).1 ∈ Y ∧ A • (permutingSymmetry h.toExt).φ (pointPairs i).2 ∈ Y ∧
    ((permutingSymmetry h.toExt).φ (pointPairs i).1, A • (permutingSymmetry h.toExt).φ (pointPairs i).2) ∈ pairConsistencyIndicator ∧
    ((permutingSymmetry h.toExt).φ (pointPairs i).1, 0) ∈ pairConsistencyIndicator
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  covers3 : IsBoundedTestFamily Y pairConsistencyIndicator r
  adm : AdmissibleSteps Y r' κ (admissibleLocalDirections h.toExt r')
  bounded_images_form_sublattice : (IntegralModelData.rayGeometry (h.matrixBlock p)).BoundedTensorSublattice (admissibleLocalDirections h.toExt r') Y pairConsistencyIndicator e ε s.point2
  kappa_nonneg2 : 0 ≤ κ
  power_bound : e + 2 * κ ≤ 1
  t_pos : 0 < t
  scaled_radius_le : t * (ρ + θ) ≤ r'
  one_le_A : 1 ≤ A
  radius_le : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end ZetaTheory.ScalarExtensionEquiv
