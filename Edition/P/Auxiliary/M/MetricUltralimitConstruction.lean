/- Reading edition
Constructs the rescaled ultralimit of pointed metric spaces from bounded families,
defining the limit distance, proving symmetry and the triangle inequality, and forming the
metric space as a separation quotient.
-/

module

public import P.Auxiliary.U.UltrafilterLimitsOfRealSequences
public import P.Auxiliary.N.NonpositivelyCurvedSpaceBasicsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure BoundedUltralimitFamily {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace BoundedUltralimitFamily
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  {o : ∀ i, X i} {s : I → ℝ}
def limitDist (x y : BoundedUltralimitFamily 𝒰 X o s) : ℝ := exists_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_scaled_dist (x y : BoundedUltralimitFamily 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (limitDist x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_ultrafilterLimit_of_bounded 𝒰 (C := C + D) ?_
  filter_upwards [hC, hD] with i h1 h2
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (dist_triangle_right (x.val i) (y.val i) (o i))
    (abs_nonneg (s i))]
theorem limitDist_self (x : BoundedUltralimitFamily 𝒰 X o s) : limitDist x x = 0 := by
  simp [limitDist]
theorem limitDist_comm (x y : BoundedUltralimitFamily 𝒰 X o s) : limitDist x y = limitDist y x := by
  simp only [limitDist, dist_comm]
theorem limitDist_triangle (x y z : BoundedUltralimitFamily 𝒰 X o s) : limitDist x z ≤ limitDist x y + limitDist y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist x z)
    ((tendsto_scaled_dist x y).add (tendsto_scaled_dist y z)) fun i => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (abs_nonneg _)
end BoundedUltralimitFamily
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (BoundedUltralimitFamily 𝒰 X o s) where
  dist x y := exists_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := BoundedUltralimitFamily.limitDist_self
  dist_comm := BoundedUltralimitFamily.limitDist_comm
  dist_triangle := BoundedUltralimitFamily.limitDist_triangle
abbrev MetricUltralimit {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (BoundedUltralimitFamily 𝒰 X o s)
namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : BoundedUltralimitFamily 𝒰 X o s) : MetricUltralimit 𝒰 X o s := SeparationQuotient.mk x
theorem dist_mk_mk (x y : BoundedUltralimitFamily 𝒰 X o s) :
    dist (mk x) (mk y) = exists_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := by
  exact SeparationQuotient.dist_mk x y
end MetricUltralimit

end AuxiliaryTheory
