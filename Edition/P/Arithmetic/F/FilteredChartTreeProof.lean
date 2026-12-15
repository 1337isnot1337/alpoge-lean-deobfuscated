/- Reading edition
Combines Gauss point criteria, standard chart reduction and pole sum lemmas to construct a
filtered chart tree model whose valuations are exactly the Gauss points of pair
coordinates.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem filtered_chart_tree_exists : FilteredChartTreeStep := by
  intro cl hI hP hL hR hK hE hIn hScaledHeight hPl hSupportFiber L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ hGroundRel
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ EnumeratesGaussValuations b v z := fun z hz =>
    hL L Ω F b hb z (transcendental_of_ne_const2 hz) (cl.poleDegree Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (normalizedCoordinate2 X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [normalizedCoordinate2, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, hList⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => hScaledHeight L Ω F b hb X.x B p (v i) hp hx ((hList _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => normalizedCoordinate2 X.x (π i).1 (π i).2) inj hg
  have full : EnumeratesGaussValuations b V.v (∑ π ∈ B.offDiag, poleFunction X.x p π) := fun w => (hList w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (poleFunction X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, hGroundRel, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨hScaledHeight L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [ReductionData5.IsRegular3, (hV.red_sum _ _ (int β.1)).1]
  exact β.2.bounded_sum27 cl.dualSpan _ _ _ (hSupportFiber L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
