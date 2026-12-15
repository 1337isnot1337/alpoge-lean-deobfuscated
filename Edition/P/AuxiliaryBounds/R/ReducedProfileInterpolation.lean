/- Reading edition
Establishes an integral identity for the reduced profile, bounds the distance of an
integer fibre interpolation from a scaled sum, and relates generic fibres of unipotent
graded data to fibre interpolations.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.S.ShearMatrixInterpolationBounds
public import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
public import P.AuxiliaryBounds.I.IntegerFibreInterpolationEstimates
public import P.AuxiliaryBounds.W.WeightedSupportFibreInterpolation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime]

theorem reduceProfile_integral_identity (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * reduceProfile k f μ ∂logMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (reduceProfile k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - reduceProfile k f) μ : ℝ) ^ 2 ∂logMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (reduceProfile k f μ : ℝ) - f μ) :=
  FibreInterpolation2.shave_step_energy_identity k hf

variable {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W)

theorem fibreInterpInt_dist_le {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hVanishAbove : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂))
    (s : ℤ) :
    dist (hDataZ p (Branch2.branchSpace k) (fun v => D.digitCone f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.digitCone (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.digitCone (f - reduceProfile k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  FibreInterpolation2.fibre_interp_weighted_support_dist_le D hk hkp hf hfμ hhi hVanishAbove he s

omit [W.IsDense] in
theorem genericFiber_eq_fibreInterpInt {k : ℕ} (hkp : k ≤ p) (E : LocalModels.Data2 W.M k)
    (hg : ∀ v, E.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).eval2 ((s : PrimeFieldClosure p), 1) = hDataZ p (Branch2.branchSpace k) E.z s :=
  (fibre_interp_int_eq_generic_fiber p (Branch2.branch_space_injective (PrimeFieldClosure p) p hkp) W.mass E
    (fun v => (hg v).trans (Branch2.int_matrix_cast_eq_branch_chart_matrix (PrimeFieldClosure p) v)) s).symm

omit [W.IsDense] in
theorem dist_genericFiber_shift_le (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : LocalModels.Data2 W.M k)
    (hg : ∀ v, E.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).eval2 ((s : PrimeFieldClosure p), 1)) (c.shiftIncrement (hDataZ p (Branch2.branchSpace k) x s)) ≤
      ∑ v, dist (E.z v) (c.shiftIncrement (x v)) := by
  have hc := Branch2.branch_space_injective (PrimeFieldClosure p) p hkp
  have h : c.shiftIncrement (hDataZ p (Branch2.branchSpace k) x s) = hDataZ p (Branch2.branchSpace k) (fun v => c.shiftIncrement (x v)) s :=
    (map_filtration_of_dim_preserving p hc c.φ (c.size2 Unit) x s).symm
  rw [genericFiber_eq_fibreInterpInt hkp E hg s, h]
  exact dist_fibre_interp_int_le_sum p hc _ _ s

end ZeroEstimates
