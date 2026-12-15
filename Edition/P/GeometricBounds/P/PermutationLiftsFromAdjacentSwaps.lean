/- Reading edition
Combines adjacent transposition lifts and independence hypotheses to construct
automorphisms implementing the prescribed conjugation formulas for arbitrary permutations.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

open Equiv

variable {d : ℕ}

private lemma permutation_lift_unique {π : Perm (Fin d)} {φ φ' : MulAut (InvolutionGroup d)} (h : IsPermutationLift π φ) (h' : IsPermutationLift π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma is_permutation_lift_one : IsPermutationLift (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [subsetWord, wordProduct2]

private lemma lt_of_adjacent_swap_lt {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (hNonzero : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem permutation_lifts_from_adjacent_lifts : PermutationLiftsFromAdjacentLifts := by
  intro hPairGadget hWIndep hIndependence d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (InvolutionGroup d), IsPermutationLift π φ ∧ (∀ g, reducedWordWeight (φ g) = reducedWordWeight g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (subsetWord P) = subsetWord (P.map π.toEmbedding) := by
    refine hIndependence d _ ⟨1, is_permutation_lift_one, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, hPsiProp, hPsiRest⟩
      obtain ⟨φ, hφ⟩ := (hPairGadget d a b).1 hab
      refine ⟨φ * ψ, ((hPairGadget d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, hWIndep d a b φ hφ, hPsiProp]
      · have hPermMono : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine lt_of_adjacent_swap_lt hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, hPsiRest P hPermMono, ((hPairGadget d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift hwSpec4 hLiftSpec17 using hex
  refine ⟨lift, ?_, hwSpec4, hLiftSpec17⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, PreservesInversions π π' → ∀ ψ, IsPermutationLift π ψ → IsPermutationLift (π' * π) (lift π' * ψ) := by
    refine hIndependence d (fun π' => ∀ π, PreservesInversions π π' → ∀ ψ, IsPermutationLift π ψ → IsPermutationLift (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [permutation_lift_unique (hlift 1) is_permutation_lift_one]
      simpa using hψ
    · rintro π' a b hab hlt IH π hPiRel ψ hψ
      obtain ⟨φ, hφ⟩ := (hPairGadget d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        permutation_lift_unique (hlift _) (((hPairGadget d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have hRelated : PreservesInversions π π' := fun p q hpq hinv => by
        refine lt_of_adjacent_swap_lt hab (by simpa [Perm.mul_apply] using hPiRel p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := hPiRel _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((hPairGadget d a b).2 φ hφ).2 _ _ hlt' (IH π hRelated ψ hψ)
  intro π π' h
  exact permutation_lift_unique (hlift _) (key π' π h (lift π) (hlift π))

end ArithmeticCore.MilnorWood2.Order
