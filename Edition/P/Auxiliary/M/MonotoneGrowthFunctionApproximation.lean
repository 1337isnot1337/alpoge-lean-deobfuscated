/- Reading edition
Defines growth function approximations with distance and normalized degree bounds and
proves their eventual simultaneous existence on finite chains with prescribed top and
bottom values.
-/

module

public import P.Auxiliary.P.ProjectiveExtendedDegreeApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GrowthApproximation

structure Good (x : ApproximableFamily Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasFiniteDegree
  controlled_approx_of_same_point : dist2 x (ApproximableFamily.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degree4 / Λ.Q f ≤ x.degree4.toReal + ε

theorem Good.mono {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε ε' : ℝ} (h : Good x f 𝔟 ε) (le : ε ≤ ε') : Good x f 𝔟 ε' :=
  ⟨h.fin, h.controlled_approx_of_same_point.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem Good.pull {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : Good x f 𝔟 ε) : Good x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull_growth_and_degree Λ).2.1.2 h.fin
  controlled_approx_of_same_point := by rw [ApproximableFamily.gen_succ_pull f h.fin]; exact h.controlled_approx_of_same_point
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [FrobeniusData.Q, pow_succ']
    rw [(𝔟.pull_growth_and_degree Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem eventually_exists_growth_function {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, Good x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, controlled_approx_of_same_point, dg⟩ := ApproximableFamily.exists_approx_energy x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, controlled_approx_of_same_point.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (ApproximableFamily.dist_le_iff_forall x (ApproximableFamily.gen Λ f₀ 𝔟 controlled_approx_of_same_point.1) ε).2 controlled_approx_of_same_point.2

omit [Infinite K] in
theorem gen_const_apply (f : ℕ) (S : M.Sub Unit) (h) : (ApproximableFamily.gen Λ f (SaturatedFamily.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedFamily.eval_const2 S _

theorem is_growth_function_const (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : Good (ApproximableFamily.constantLift Λ S) f (SaturatedFamily.const S) ε where
  fin := (SaturatedFamily.const_finiteDegree_and_degree_zero S).1
  controlled_approx_of_same_point := by rwa [show ApproximableFamily.gen Λ f (SaturatedFamily.const S) _ = ApproximableFamily.constantLift Λ S from Subtype.ext (gen_const_apply f S _), valDist_self]
  dg := by rw [(SaturatedFamily.const_finiteDegree_and_degree_zero S).2, ApproximableFamily.energy_basic_eq_zero]; simpa using hε

theorem normalized_degree_lower_bound {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.HasFiniteDegree),
    dist2 x (ApproximableFamily.gen Λ f 𝔡 h) ≤ η → x.degree4.toReal - ε ≤ 𝔡.degree4 / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : SaturatedFamily M), 0 ≤ 𝔡.degree4 / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.degree_nonneg (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.degree4.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.degree4.toReal - ε) < x.degree4 := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h controlled_approx_of_same_point => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (ApproximableFamily.dist_le_iff_forall x (ApproximableFamily.gen Λ f 𝔡 h) η).1 controlled_approx_of_same_point⟩)

theorem reduction_baseChange {x y : ApproximableFamily Λ M} (le : y ≤ x) (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, Good x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, Good y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := normalized_degree_lower_bound hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (eventually_exists_growth_function hy hδ).mono fun f ⟨𝔟, hFiniteDegree⟩ 𝔠 hSpec => ?_⟩
  have both := dist_sup_inf_le_add y (ApproximableFamily.gen Λ f 𝔟 hFiniteDegree.fin) x (ApproximableFamily.gen Λ f 𝔠 hSpec.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← ApproximableFamily.gen_inf, ← ApproximableFamily.gen_sup] at both
  have graded_piece_le_lift := hFiniteDegree.controlled_approx_of_same_point
  have lift_graded_le := hSpec.controlled_approx_of_same_point
  refine ⟨𝔟.inf2 𝔠, fun _ => inf_le_right, hFiniteDegree.fin.inf2 hSpec.fin, ?_, ?_⟩
  · linarith [valDist_nonneg x (ApproximableFamily.gen Λ f (𝔟.join2 𝔠) (hFiniteDegree.fin.join2 hSpec.fin))]
  · have join := env f _ (hFiniteDegree.fin.join2 hSpec.fin)
      (by linarith [valDist_nonneg y (ApproximableFamily.gen Λ f (𝔟.inf2 𝔠) (hFiniteDegree.fin.inf2 hSpec.fin))])
    have sub := div_le_div_of_nonneg_right (SaturatedFamily.drop hFiniteDegree.fin hSpec.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [hFiniteDegree.dg, hSpec.dg]

theorem eventually_monotone_approximation (s : Finset (ApproximableFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M))) (hs : ∀ x ∈ s, x.degree4 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ApproximableFamily Λ M → SaturatedFamily M, MonotoneOn F s ∧ ∀ x ∈ s, Good x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : ApproximableFamily Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SaturatedFamily.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.degree4 ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hChain4 : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (eq_of_le_of_val_le h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : ApproximableFamily Λ M, x.degree4 ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : ApproximableFamily Λ M → SaturatedFamily M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, Good x f (F x) δ) → ∃ 𝔠, Good x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨ApproximableFamily.constantLift Λ ⊤, by simp [ApproximableFamily.energy_basic_eq_zero], le_top.trans ApproximableFamily.const_top.ge,
          fun f δ F hδ _ _ => ⟨_, is_growth_function_const f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := reduction_baseChange le hx (hs y (by simp)) hε
    filter_upwards [ext, ih hChain4 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, hSpec, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, hExt, hFiniteDegree⟩ := ext 𝔠 hSpec
    have to_combined_input : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [to_combined_input b hb', Function.update_self]; exact hExt.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [to_combined_input a ha', to_combined_input b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [to_combined_input a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ := fun e => le_top.trans (SaturatedFamily.const_top_apply e).ge
omit [Infinite K] in
theorem const_bot_le (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 := fun e => (SaturatedFamily.const_bot_apply e).le.trans bot_le

theorem eventually_monotone_approx_with_ends (s : Finset (ApproximableFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M)))
    (hs : ∀ x ∈ s, x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ApproximableFamily Λ M → SaturatedFamily M, MonotoneOn F s ∧
      (∀ x ∈ s, Good x f (F x) ε) ∧ F ⊤ = SaturatedFamily.const ⊤ ∧ F ⊥ = SaturatedFamily.const ⊥ := by
  classical
  filter_upwards [eventually_monotone_approximation s chain hs hε] with f ⟨F, mono, good⟩
  let G : ApproximableFamily Λ M → SaturatedFamily M := fun x => if x = ⊤ ∨ x = ⊥ then SaturatedFamily.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = SaturatedFamily.const ⊤ := by simp [G, ApproximableFamily.top_apply2]
  have bot : G ⊥ = SaturatedFamily.const ⊥ := by simp [G, ApproximableFamily.bot_apply2]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact le_const_top _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact const_bot_le _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← ApproximableFamily.const_top]; exact is_growth_function_const f ⊤ hε.le
      · rw [bot, ← ApproximableFamily.const_bot]; exact is_growth_function_const f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end GrowthApproximation
end LocalModels
end AuxiliaryTheory
