/- Reading edition
Establishes the rank distance specification for finite point families and proves squared
distance convexity along metric segments and the quadrilateral inequality.
-/

module

public import P.Auxiliary.L.LogComplexityFunctionals
public import Q.AdditionalResults.G.GeodesicExtensionAndSquaredDistance

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    Place2.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.g_nonneg2 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expWeight y (F.g y + 1), F.g y + 1, id,
    F.expWeight_isValuation y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.d_expWeight y h0, mul_div_cancel₀ _ h0.ne']

theorem dist_sq_le_of_segment {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  MetricGeometry.GeometricPoint2.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem normalize_to_quadric (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := Place2.four_point_sq_ineq (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.d_comm b c, F.d_comm e a]
  exact this

end TensorValuation

end AuxiliaryTheory
