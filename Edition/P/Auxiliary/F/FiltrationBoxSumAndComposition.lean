/- Reading edition
Proves x ⊞₂ y = sum2 x y via CAT(0) midpoints and derives joint-measure, finite-range
supermodular degree, composition, truncation, discretization, and closedness facts.
-/

module

public import P.Auxiliary.F.FiltrationScalingAndOppositePairs
import P.Auxiliary.F.FiltrationPairingAndCATZero
import P.Auxiliary.F.FiltrationTruncationAndDiscretization
import P.Auxiliary.F.FiltrationDenseApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem box_eq_sum (x y : Filtration2 L) : x ⊞₂ y = sum2 x y := by
  have left : dist x (scaleFiltration (1 / 2) (sum2 x y)) ≤ 1 / 2 * dist x y := (FiltrationCalculus.dist_left_half_sum x y).le
  have right : dist (scaleFiltration (1 / 2) (sum2 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, sum_comm2, FiltrationCalculus.dist_left_half_sum, dist_comm]; linarith
  rw [box, CompleteCATZeroSpace.mid, ← CompleteCATZeroSpace.eq_geodesic_of_dist_le (by norm_num) left right, ← smul_eq_scaleFiltration, ← mul_smul]
  norm_num
theorem box_step_eq_iInf_iSup_inf (x y : Filtration2 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [box_eq_sum, step_sum]
theorem inner_eq_integral_mul (x y : Filtration2 L) : pairing2 x y = ∫ p, p.1 * p.2 ∂jointMeasure x y := by
  rw [pairing2, norm2, norm2, zero_eq_const, FiltrationCalculus.dist_const_zero_sq, FiltrationCalculus.dist_const_zero_sq, FiltrationCalculus.dist_sq_eq_inner, ← gram2]
  ring
theorem distribution_box (x y : Filtration2 L) : (x ⊞₂ y).marginalMeasure = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [box_eq_sum, measure_sum]
theorem integratedDegree_box_ge (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : Filtration2 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [box_eq_sum]
  exact integratedDegree_add_le_sum deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitz_truncate (A : ℝ≥0) : LipschitzWith 1 (truncate2 A : Filtration2 L → Filtration2 L) := FiltrationCalculus.lipschitz_truncate A
theorem dist_truncate_sq (A : ℝ≥0) (x : Filtration2 L) : dist x (x.truncate2 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.marginalMeasure :=
  FiltrationCalculus.dist_truncate_sq A x
theorem dist_discretize_le {δ θ : ℝ} (hδ : 0 < δ) (x : Filtration2 L) : dist x (x.discretize δ θ hδ) ≤ δ * √(mass2 L) :=
  FiltrationCalculus.dist_discretize_le hδ x
theorem integratedDegree_box_ge_sublattice (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Filtration2 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [box_eq_sum]
  exact ⟨integratedDegree_add_le_sum deg P h0 sup hx hy hx' hy', sum_step_mem_sublattice hx hx' hy'⟩
theorem box_mono {x x' y y' : Filtration2 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [box_eq_sum, box_eq_sum]; exact FiltrationCalculus.sum_mono2 h h'
theorem jointMeasure_box_right (x y : Filtration2 L) : jointMeasure x (x ⊞₂ y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [box_eq_sum, jointMeasure_sum_right]
theorem box_const (x : Filtration2 L) (c : ℝ) : x ⊞₂ const c = x.translate2 c := by rw [box_eq_sum, FiltrationCalculus.sum_const2]
theorem box_translate_left (x y : Filtration2 L) (c : ℝ) : x.translate2 c ⊞₂ y = (x ⊞₂ y).translate2 c := by
  rw [box_eq_sum, box_eq_sum, FiltrationCalculus.sum_translate_left]
theorem box_comp_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (x : Filtration2 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [box_eq_sum, FiltrationCalculus.sum_comp_comp]
theorem box_comp_box_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (V x : Filtration2 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [box_eq_sum, box_eq_sum, box_eq_sum, FiltrationCalculus.sum_comp_sum_comp]
theorem comp_id2 (h : MonotoneWithLinearGrowth id) (x : Filtration2 L) : comp id h x = x := FiltrationCalculus.comp_id2 h x
theorem smul_eq_comp (t : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => t * a) (x : Filtration2 L) : t • x = comp _ h x := FiltrationCalculus.scale_eq_comp t h x
theorem truncate_eq_comp (A : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => max (-A) (min A a)) (x : Filtration2 L) : truncate2 A x = comp _ h x :=
  FiltrationCalculus.truncate_eq_comp A h x
theorem dist_comp_sq (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (x : Filtration2 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.marginalMeasure := FiltrationCalculus.dist_comp_sq φ ψ hφ hψ x
theorem lipschitz_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Filtration2 L → Filtration2 L) := FiltrationCalculus.lipschitz_comp h hK
theorem tendsto_truncate (x : Filtration2 L) : Tendsto (fun A : ℝ≥0 => truncate2 A x) atTop (𝓝 x) := FiltrationCalculus.tendsto_truncate x
theorem dist_le_of_le_translate {x y : Filtration2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate2 δ) (h₂ : y ≤ x.translate2 δ) :
    dist x y ≤ δ * √(mass2 L) := FiltrationCalculus.dist_le_of_le_translate hδ h₁ h₂
theorem isClosed_le2 : IsClosed {p : Filtration2 L × Filtration2 L | p.1 ≤ p.2} := FiltrationCalculus.isClosed_le2
theorem isClosed_steps_mem {S : Set L} (hS : ValuedLattice.valClosure S ⊆ S) : IsClosed {x : Filtration2 L | ∀ a, x.step a ∈ S} :=
  FiltrationCalculus.isClosed_steps_mem hS
end Filtration2

end AuxiliaryTheory
