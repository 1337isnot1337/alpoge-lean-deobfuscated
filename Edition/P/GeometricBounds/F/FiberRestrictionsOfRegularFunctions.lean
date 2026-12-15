/- Reading edition
Compares fibers with coordinate slices and transfers holomorphicity and regularity from a
fibered cover to its individual fibers.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Hyperbolic2 (ComplexVec)

variable {B Y : Type}

theorem eval_fiber_delta (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) (x : B) (t : ComplexVec 1) :
    MvPolynomial.eval t (fiber4 C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [fiber4, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem slice_delta_eq_fiber_delta (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (fiber4 C T q x).Δ := by
  simp only [BranchedDomain.slice, fiber4]
  congr 2
  funext i
  fin_cases i <;> simp

theorem slice_proj_eq_fiber_proj (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) (x : B) (a : ComplexVec 2) :
    (T.slice a).p = (fiber4 C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : BranchedDomain B 1} {T : BranchedDomain Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem IsFiberedCover.fiber_domain_subset_slice (h : IsFiberedCover C T q) (x : B) :
    (fiber4 C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem IsFiberedCover.holomorphic_fiber_of_slice (h : IsFiberedCover C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).IsRegularAlong f) :
    (fiber4 C T q x).IsRegularAlong f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.fiber_domain_subset_slice x (hσ.2.2 ξ hξ).1,
    by rw [slice_proj_eq_fiber_proj C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem IsFiberedCover.holomorphic_fiber (l : GenericSliceProperties) (h : IsFiberedCover C T q) (hx : x ∈ C.Ω) (hf : T.IsRegularAlong f) :
    (fiber4 C T q x).IsRegularAlong f :=
  h.holomorphic_fiber_of_slice (((l 1 Y T h.2.1).2 _ (by rw [slice_delta_eq_fiber_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem IsFiberedCover.regular_function_fiber (l : GenericSliceProperties) (h : IsFiberedCover C T q) (hx : x ∈ C.Ω) (hf : T.IsRegularFunction f) :
    (fiber4 C T q x).IsRegularFunction f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [slice_delta_eq_fiber_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [slice_delta_eq_fiber_delta C T q x, slice_proj_eq_fiber_proj C T q x] at hc
  exact ⟨h.holomorphic_fiber_of_slice h1, a, c, fun y hy => hc y (h.fiber_domain_subset_slice x hy)⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
