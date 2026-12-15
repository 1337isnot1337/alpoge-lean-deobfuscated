/- Reading edition
Shows that local approximation data and weight systems for a weight set extend to its
closure under negation, assuming the property transfers from μ to −μ.
-/

import P.PureShimura.C.CartanModelLieAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 moduleValue2 : Set (IntVector r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (IntVector r)} (a : 𝓜 ⊆ moduleValue2) (b : ∀ μ ∈ moduleValue2, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : IntVector r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ moduleValue2, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem OddBlockData.pm (t : OddBlockData A 𝓜 I I' β) : OddBlockData A moduleValue2 I I' β := ⟨t.sub, fun v m => (t.liftArgumentPerm v m).imp_right (And.imp_left fun h =>
  LieFrameReduction.pm b h (by simp)), fun i v => LieFrameReduction.pm b (t.level2 i v) (by simp), fun v => LieFrameReduction.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem HasRootRealization.pm (t : HasRootRealization A 𝓜) : HasRootRealization A moduleValue2 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.height_bound_of_offdiag.pm a b, LieFrameReduction.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.inner_frame_apply_eq_matrix_sum i
      ⟨n, g, β', c.pm a b, d.isActiveSlot, d.ex, d.sep, LieFrameReduction.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end PureShimura2.LieFrameReduction
