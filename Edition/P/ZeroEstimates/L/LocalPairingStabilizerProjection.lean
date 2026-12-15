/- Reading edition
Shows continuity and renaming invariance of local pairing and proves that projection onto
stabilizer fixed points cannot decrease it under finite support and invariance
assumptions.
-/

module
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates
public import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem localPairing_smul_invariant {g : RenamingGroup} (hg : ∀ s', g • η.eval2 s' = η.eval2 s') (z : W.M.F) :
    ProjectiveFiltration.localPairing s (g • z) η = ProjectiveFiltration.localPairing s z η := by
  have hη : η.hom (W.act.hom g) (W.hActDim g Unit) = η :=
    ProjectiveFiltration.ext_genericFiber _ _ fun s' => by rw [ProjectiveFiltration.generic_fiber_hom]; exact hg s'
  conv_lhs => rw [← hη]
  exact ProjectiveFiltration.local_pairing_hom η s z (W.act.hom g) (W.hActDim g Unit)

theorem continuous_local_pairing : Continuous fun z : W.M.F => ProjectiveFiltration.localPairing s z η := by
  refine LipschitzWith.continuous (K := (norm2 η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm η s z z'
  have h2 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ norm2 η from dist_nonneg)]
  constructor <;> linarith

theorem localPairing_le_stabilizerProj {Δ : Type} {T : SampleDomain → Δ} {I : Finset CoordSlot} (hT : DependsOn T (I : Set CoordSlot)) {u : W.M.F}
    (hu : SupportedOn I u) (hinv : ∀ g : RenamingGroup, rename2 g T = T → ProjectiveFiltration.localPairing s (g • u) η = ProjectiveFiltration.localPairing s u η) :
    ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s (stabilizerProj T u) η := by
  refine EquivariantIndependence.stabilizerProj_mem_of_orbit_subset (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s w η}) ⟨isClosed_le continuous_const (continuous_local_pairing η s), ?_, ⟨u, show ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s x η := hx
    have hy' : ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s y η := hy
    refine le_trans ?_ (ProjectiveFiltration.local_pairing_concave η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end ZeroEstimates.Cone
