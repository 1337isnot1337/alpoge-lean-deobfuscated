/- Reading edition
Combines growth-function properties of iterated Ackermann functions with the section and
finite-set reductions to prove the explicit Ackermann-type height inequalities and an
integer lift statement.
-/

import P.Arithmetic.F.FiniteSetBoundFromSections
import P.Arithmetic.G.GenusTwoFromFiniteSpecialisations
import P.Arithmetic.S.SizedSectionHeightBounds
import P.Arithmetic.A.AuxiliaryEstimatesAssemblyPart2
import P.GeometricBounds.I.IteratedGrowthConeHeightReduction
import P.GeometricBounds.A.AuxiliaryParameterEstimateAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle
import P.Arithmetic.T.TowerHeightByDistinctCoordinates
import P.Arithmetic.P.PowerSectionLiftStep

namespace ArithmeticCore.EffectiveSectionBounds

open V.Vojta MilnorWood2 MilnorWood2.CombinedExplicitBoundsForm

structure GaloisBasis (G : ℕ → ℕ) : Prop where
  good : Good G
  additionLawsExistIff : Size2.BoxEstimates G
  sectionFamily_exists : HeightTransfer2.QuantitativeMatrixDescent G (jump2 G)
  periodBounds_simplify : HoldsAbove G SectionHeightBound

theorem jump_bound_of_imported_pair_height {G₀ G K : ℕ → ℕ} (h₀ : Good G) (hK : Good K) (le : ∀ b, jump2^[9] G b ≤ K b) (hDomination : ∀ b, G₀ b ≤ K b)
    (v : ProofSteps.ImportedPairHeightWith G₀) : GaloisBasis (jump2 K) := by
  have t := assemble_quantitative_inputs (h₀.jump_iterate_step_bounded 3) fun _ h => size_holds_of_iterated_lift _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize jump2 (jump2^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump2.jump2.jump2.jump2
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → HoldsAbove A^[99 ^ 0] P → HoldsAbove K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.bounded_section_after_four_jumps t CombinedExplicitBoundsForm.log_jacobian_and_span_steps Cone.cone_height_reduction_steps).next h₈)
  have additionLawsExistIff := down le (((((t.additionLawsExistIff.next h₄).next h₄.jump2).next h₄.jump2.jump2).next h₄.jump2.jump2.jump2).next h₈)
  have hHolds0 := hK.holds_above_succ_of_lift 0 fun _ h => sizedSectionBound_of_vojta hDomination h (additionLawsExistIff.at hK 0) v
  have hSmall0 := hK.holds_above_succ_of_lift 0 fun _ h => HeightTransfer2.power_section_lift_holds _ _ h (additionLawsExistIff.at hK 0) (small.at hK 0)
  have hHolds1 := (hK.holds_above_succ_of_lift 1 fun _ h => sectionHeightBound_of_sized h (hHolds0.at hK 1) (hSmall0.at hK 1)).next hK
  have h₉ := hK.jump2
  have hAt0 := (additionLawsExistIff.next hK).at h₉ 0
  exact ⟨h₉, hAt0, HeightTransfer2.geodesic_profile_to_matrix_descent _ _ (tower_height_bound5 t.lift t.etale t.dual t.ext _ h₉ hAt0), hHolds1⟩

theorem isGrowthFunction_iterate_five {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : Good f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem ack_iterate_isGrowthFunction {m : ℕ} (hm : 3 ≤ m) : Good (ack m)^[5] := isGrowthFunction_iterate_five (ack_mono_right m) fun x => by
  have := eight_mul_two_pow_le_ack_add_three hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem effective_bound_le_ack (b : ℕ) : ProofSteps.weakAckermannBound b ≤ (ack 16)^[5] b := by
  have hIterBound : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [ProofSteps.weakAckermannBound, three]
  refine amplify_growth_le_ack_succ_iterate (m := 15) (by norm_num) (amplify_growth_le_ack_succ_iterate (m := 14) (by norm_num) (amplify_growth_le_ack_succ_iterate (m := 13) (by norm_num)
    (hIterBound _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem exists_good_growth_function : ∃ G, GaloisBasis G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, jump2 (jump2 G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ iterate_ack_le_ack_succ k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, ProofSteps.weakAckermannBound b ≤ (ack m)^[5] b) → ∃ G, GaloisBasis G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, jump2 (jump2 G) b ≤ ack (m + 4) (b + 5) := fun m hm hDomination => by
    have le : ∀ b, jump2^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (iterate_amplify_le_ack_iterate (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := jump_bound_of_imported_pair_height (ack_iterate_isGrowthFunction (by norm_num)) (ack_iterate_isGrowthFunction (m := m) (by omega)) le hDomination explicit_inequalities_proved.1.2.1
    have j₁ := amplify_growth_le_ack_succ_iterate (m := m) (by omega) fun _ => le_rfl
    generalize jump2 (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) effective_bound_le_ack

theorem GaloisBasis.finite_set_bound_of_jump_iterate {G : ℕ → ℕ} (k : GaloisBasis G) : HoldsAbove (jump2 G)^[99 ^ 1] FiniteSetHeightBound :=
  k.good.jump2.holds_above_succ_of_lift 0 fun _ h => finiteSetBound_of_sectionBound transcendental_specialisation_criterion k.good h k.additionLawsExistIff k.sectionFamily_exists (k.periodBounds_simplify _ fun _ => le_rfl)

theorem explicit_inequalities_hold : ExplicitInequalities2 :=
  have ⟨_, k, a, b⟩ := exists_good_growth_function
  ⟨k.periodBounds_simplify _ a, k.finite_set_bound_of_jump_iterate.next k.good.jump2 (by norm_num) _ b⟩

theorem nonempty_lift_int : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ FiniteSetHeightBound G :=
  have ⟨_, k, _, b⟩ := exists_good_growth_function
  ⟨_, k.good.jump2.lift_of_iterate_bound 1 fun g => (k.good.jump2.iterate_le_of_le_ninety_nine (by norm_num) g).trans (b g),
    k.finite_set_bound_of_jump_iterate _ fun _ => le_rfl⟩

end ArithmeticCore.EffectiveSectionBounds
