/- Reading edition
Combines section pair existence, ideal containment for bounded tangent functionals, and
the section pair span statement to show scaled weight thirty two sections lie in the
integral span of Wronskian products.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem span_of_inputs : SpanOfInputs := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf hP2
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.base23 E hE.filtration11.1
  have hBound := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.nodeSupport2 := fun β h => (Finset.mem_filter.mp (hE.filtration11.1 h)).1
  obtain ⟨u, hu, v, hvSpec, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.base23 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact hBound γ 1 (M.ring T.point_bound_inputs.saturated_of_lift_base γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.swap_mem_branches_iff.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine hBound γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (hP2 γ) fun h => ?_
      have := hP2 _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.jetData L Ω F t₀ hB X b S M hM.pre γ
        (S.swap_mem_branches_iff.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact add_mem_integral_span (map_mem_integral_span (.mulRight Ω u) (fun a h => subset_integralSpan (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (map_mem_integral_span (.mulRight Ω v) (fun a h => subset_integralSpan (by exact ⟨a, h, v, hvSpec, rfl⟩)) ht)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
