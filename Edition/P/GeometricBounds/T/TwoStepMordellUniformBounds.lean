/- Reading edition
Combines cone and height estimates to obtain a uniform bound using two growth jumps, then
derives the two-step Mordell corollary.
-/

import P.GeometricBounds.G.GenusPointHeightBoundAssembly
import P.Vojta.G.GrowthIterationAndJumpClosure

open NumberField Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.Genus2
open Cone

theorem two_step_bound_mono (hFacts : ArithmeticModel.FinitePlaceFacts) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : PointHeightAt2 g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : PointHeightAt2 g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (hFacts.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem size_mono37 {Q : System} {s s' : ℕ} (h : Q.Size2 s) (hs : s ≤ s') : Q.Size2 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 s P → Bounded2 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem bound_le_iterate_six {H : ℕ → ℕ} (hH : Good H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.thousand_le_iterate s)
  have a : 4 * g ≤ H^[3] s := hH.val_prod_le_add four (hg.trans (hH.le_growth_iterate 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.val_add_le a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.two_pow_le_growth (hH.twice_pow_le b (by omega)), hH.factorial_le_growth (hH.twice_pow_le (x := 4 * g + 2) (by omega) c)⟩

theorem two_step_bound_of_height (hFacts : ArithmeticModel.FinitePlaceFacts) (Lemmas2 : ExistsBoundedSystem) (additionLawsExistIff : ForAllMarkedSystems System.BoxEstimates)
    (forms2 : ForAllMarkedSystems System.Approximation3) (markedHeight : MarkedHeightFromSystemHeights) {G : ℕ → ℕ} (hG : Good G) (height : UniformConeHeightBound G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : PointHeightAt2 g s (1 / (s + 1)) (jump2 (jump2 G) s) := by
  have hH := hG.jump2
  have le : s ≤ jump2 G s := (hH.lowerTail s).le
  have h := markedHeight g (jump2 G s) (1 / ((jump2 G s : ℕ) + 1)) (G (jump2 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := Lemmas2 G (jump2 G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (size_mono37 size (hH.1 hg)) (additionLawsExistIff g S Q co cell pos hQ) (forms2 g S Q co cell pos hQ)⟩
  refine two_step_bound_mono hFacts h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := bound_le_iterate_six hH hg
  have one : jump2 G s ≤ (jump2 G)^[1] s := le_rfl
  have a : G (jump2 G s) ≤ (jump2 G)^[2] s := (hG.le_jump _).trans (hH.growth_le_step one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (jump2 G)^[8] s :=
    hH.val_add_le (hH.up c₁ (by norm_num)) (hH.val_add_le c₂ c₂)
  have c := hH.val_add_le (hH.up a (by norm_num : 2 ≤ 9)) (hH.val_prod_le_add (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.iterate_le_of_le_ninety_nine (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem two_step_corollary_of_uniform (hFacts : ArithmeticModel.FinitePlaceFacts) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (H s)) : CurveReductionHeightExists := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, two_step_bound_mono hFacts (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end ArithmeticCore.MilnorWood2.Genus2
