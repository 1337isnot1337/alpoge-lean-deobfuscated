/- Reading edition
Shows valuation distances form a valid metric specification and satisfy a CAT(0)-type
comparison inequality at interpolated points plus a four-point quadrilateral inequality.
-/

module

public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
public import Q.SpecialSubvarieties.G.GeodesicExtensionAndSquaredDistance

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    Place2.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.g_nonneg2 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expWeight y (F.g y + 1),
    F.g y + 1, id, F.expWeight_isValuation y (by linarith) h0, h0, ?_⟩
  simp [F.d_expWeight y h0, mul_div_cancel₀ _ h0.ne']

theorem dist_sq_le_of_segment {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using CurveModel2.GeometricPoint2.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [Place2.M.IsBetweenAt, h₁, h₂]) 3

theorem distance_bounds (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.d_comm c b, F.d_comm a e] using Place2.four_point_sq_ineq (F.spec ![a, b, c, e]) 0 1 2 3

end TensorValuation

end AuxiliaryTheory
