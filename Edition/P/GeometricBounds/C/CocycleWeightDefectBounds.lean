/- Reading edition
Shows that the weight defect of the reduced-word weight is antisymmetric and bounded by
one, and that conjugating by factorial powers of the Coxeter element preserves the cocycle
or shifts its defect.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy.CocycleWeightDefect
open ArithmeticCore.MilnorWood2.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma square_point_mul4 (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma lift_word_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma square_point_one4 (v : V) : walkEndpoint ε v 1 = v := (hW d V ε v).2.1

lemma lift_word_one2 (v : V) : exists_conjugating ε v 1 = 1 := (hW d V ε v).2.2.1

lemma square_point_lift_word (v : V) (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma action_pow_factorial (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [square_point_one4 hW ε]
  | succ k ih => rw [pow_succ, square_point_mul4 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma action_pow_factorial_inv (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g ^ m)⁻¹ = v := by
  have h := square_point_mul4 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, square_point_one4 hW ε, action_pow_factorial hW ε m hm] at h
  exact h.symm

lemma cocycle_mul_congr_middle (u : V) (z x y w : Order.InvolutionGroup (d + 2)) (hz : walkEndpoint ε u z = u)
    (h : exists_conjugating ε u x = exists_conjugating ε u y) : exists_conjugating ε u (z * x * w) = exists_conjugating ε u (z * y * w) := by
  have he : walkEndpoint ε u x = walkEndpoint ε u y := by
    rw [← square_point_lift_word hW ε u x, h, square_point_lift_word hW ε u y]
  rw [mul_assoc, mul_assoc, lift_word_mul hW ε u z (x * w), lift_word_mul hW ε u z (y * w), hz,
    lift_word_mul hW ε u x, lift_word_mul hW ε u y, h, he]

end Walk

lemma generator_product_mem_subgroup (S : Finset (Fin (d + 2))) : subsetWord S ∈ sub2 S := by
  unfold subsetWord wordProduct2 sub2
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section Auxiliary61

variable (hC : ReducedWordCofinalWeight)
include hC

lemma ne_one_of_weightDefect_eq_one (a b : Order.InvolutionGroup (d + 2)) (h : weightDefect reducedWordWeight a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : reducedWordWeight (1 : Order.InvolutionGroup (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [weightDefect, h1] at h
  · subst hb
    simp only [weightDefect, mul_one, h1, (hC d).inv] at h
    omega

end Auxiliary61

section Iteration

variable (hC : ReducedWordCofinalWeight)
include hC

lemma reducedWordWeight_one : reducedWordWeight (1 : Order.InvolutionGroup (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma weightDefect_antisymm (a b : Order.InvolutionGroup (d + 2)) : weightDefect reducedWordWeight a b = -weightDefect reducedWordWeight b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold weightDefect
  linarith

lemma weight_defect_self2 (a : Order.InvolutionGroup (d + 2)) : weightDefect reducedWordWeight a a = 0 := by
  unfold weightDefect
  rw [inv_mul_cancel, reducedWordWeight_one hC]
  ring

lemma weight_defect_one_left (b : Order.InvolutionGroup (d + 2)) : weightDefect reducedWordWeight 1 b = 0 := by
  unfold weightDefect
  rw [inv_one, one_mul, reducedWordWeight_one hC]
  ring

lemma weight_defect_one_right (a : Order.InvolutionGroup (d + 2)) : weightDefect reducedWordWeight a 1 = 0 := by
  rw [weightDefect_antisymm hC, weight_defect_one_left hC, neg_zero]

lemma weightDefect_bounded (a b : Order.InvolutionGroup (d + 2)) :
    weightDefect reducedWordWeight a b ≤ 1 ∧ -1 ≤ weightDefect reducedWordWeight a b := by
  by_cases ha : a = 1
  · subst ha; rw [weight_defect_one_left hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [weight_defect_one_right hC]; omega
  by_cases hab : a = b
  · subst hab; rw [weight_defect_self2 hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma weight_defect_cocycle2 (x y z : Order.InvolutionGroup (d + 2)) :
    weightDefect reducedWordWeight x y + weightDefect reducedWordWeight y z = weightDefect reducedWordWeight x z + weightDefect reducedWordWeight (x⁻¹ * y) (x⁻¹ * z) := by
  unfold weightDefect
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma weight_defect_eq_one_trans {x y z : Order.InvolutionGroup (d + 2)} (h₁ : weightDefect reducedWordWeight x y = 1)
    (h₂ : weightDefect reducedWordWeight y z = 1) : weightDefect reducedWordWeight x z = 1 := by
  have h := weight_defect_cocycle2 x y z
  have b₁ := weightDefect_bounded hC x z
  have b₂ := weightDefect_bounded hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end Iteration

section Boundary

variable (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma square_point_inv_eq_self (u : V) (x : Order.InvolutionGroup (d + 2)) (h : walkEndpoint ε u x = u) :
    walkEndpoint ε u x⁻¹ = u := by
  have := square_point_mul4 hW ε u x x⁻¹
  rw [mul_inv_cancel, square_point_one4 hW ε, h] at this
  exact this.symm

lemma isAdapted_coxeter_pow_mul (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.InvolutionGroup (d + 2))
    (hz : walkEndpoint ε u (subsetWord S ^ j) = u) (hy : NotInPowerOrbit ε S u y) : NotInPowerOrbit ε S u (subsetWord S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := square_point_inv_eq_self hW ε u _ hz
  have := cocycle_mul_congr_middle hW ε u (subsetWord S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma isAdapted_mul_coxeter_pow {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.InvolutionGroup (d + 2)) (hy : NotInPowerOrbit ε S u y) : NotInPowerOrbit ε S u (y * subsetWord S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : walkEndpoint ε u (y * subsetWord S ^ m) = walkEndpoint ε u (subsetWord S ^ n) := by
    rw [← square_point_lift_word hW ε u, hn, square_point_lift_word hW ε u]
  have hsplit : subsetWord S ^ n = subsetWord S ^ (n - m) * subsetWord S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, lift_word_mul hW ε, lift_word_mul hW ε] at hn
  rw [hsplit, square_point_mul4 hW ε, square_point_mul4 hW ε, action_pow_factorial hW ε m hm,
    action_pow_factorial hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma cocycle_conj_coxeter_pow_dichotomy (hC : ReducedWordCofinalWeight) (hW : wordActionLaws) (hChain15 : OrbitWeightDichotomy)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.InvolutionGroup (d + 2)) (hr : r ∈ sub2 S) :
    exists_conjugating ε u ((subsetWord S ^ m)⁻¹ * r * subsetWord S ^ m) = exists_conjugating ε u r ∨
      weightDefect reducedWordWeight (exists_conjugating ε u r) (exists_conjugating ε u ((subsetWord S ^ m)⁻¹ * r * subsetWord S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : walkEndpoint ε u (subsetWord S ^ m) = u := action_pow_factorial hW ε m hm u _
  have hActInvPowEq : walkEndpoint ε u (subsetWord S ^ m)⁻¹ = u := action_pow_factorial_inv hW ε m hm u _
  have hMemSub : subsetWord S ∈ sub2 S := generator_product_mem_subgroup S
  have hPowMemSub : ∀ k : ℕ, subsetWord S ^ k ∈ sub2 S := fun k => pow_mem hMemSub k
  by_cases hoff : NotInPowerOrbit ε S u r
  swap
  · left
    simp only [NotInPowerOrbit, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [cocycle_mul_congr_middle hW ε u _ _ _ _ hActInvPowEq hn]
    have : (subsetWord S ^ m)⁻¹ * subsetWord S ^ n * subsetWord S ^ m = subsetWord S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have hPowerFixes : walkEndpoint ε u (subsetWord S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have hAdaptedMulPow : ∀ y, NotInPowerOrbit ε S u y → NotInPowerOrbit ε S u (subsetWord S ^ m * y) := fun y hy => by
    have := isAdapted_coxeter_pow_mul hW ε S u (m : ℤ) y hPowerFixes hy
    rwa [zpow_natCast] at this
  have hMulAdapted : NotInPowerOrbit ε S u (r * subsetWord S ^ m) := isAdapted_mul_coxeter_pow hW ε hm S u r hoff
  have hAdaptedAndMem : ∀ k : ℕ, NotInPowerOrbit ε S u (subsetWord S ^ (m * k) * r) ∧ subsetWord S ^ (m * k) * r ∈ sub2 S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨hAdaptedMulPow _ ih.1, mul_mem (hPowMemSub m) ih.2⟩
  have hchain := (hChain15 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ sub2 S → NotInPowerOrbit ε S u g → h ∈ sub2 S → NotInPowerOrbit ε S u h → ∀ n : ℤ,
      walkEndpoint ε u (subsetWord S ^ n) = u → weightDefect reducedWordWeight (exists_conjugating ε u (subsetWord S ^ n * g))
        (exists_conjugating ε u (subsetWord S ^ n * h)) = weightDefect reducedWordWeight (exists_conjugating ε u g) (exists_conjugating ε u h) :=
    fun g h hg hgSpec hh hhSpec n hn => ((hChain15 d V ε S u).2 h hh hhSpec).2.2.2.2 g hg hgSpec n u hn
  have hPowSuccMul : ∀ k : ℕ, subsetWord S ^ (m * (k + 1)) * r = subsetWord S ^ (m : ℤ) * (subsetWord S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have hWeightDefect : ∀ k : ℕ, weightDefect reducedWordWeight (exists_conjugating ε u (subsetWord S ^ (m * k) * r))
      (exists_conjugating ε u (subsetWord S ^ (m * (k + 1)) * r)) = weightDefect reducedWordWeight (exists_conjugating ε u r) (exists_conjugating ε u (subsetWord S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hPowSuccMul k, hPowSuccMul (k + 1), hconj _ _ (hAdaptedAndMem k).2 (hAdaptedAndMem k).1 (hAdaptedAndMem (k + 1)).2 (hAdaptedAndMem (k + 1)).1 _ hPowerFixes, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have hNApply := hN (m * (N + 1)) (by nlinarith)
  have hr1 : exists_conjugating ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, lift_word_one2 hW ε] at this
  have hMulRNeOne : exists_conjugating ε u (subsetWord S ^ m * r) ≠ 1 := by
    have := hAdaptedMulPow r hoff 0
    rwa [zpow_zero, lift_word_one2 hW ε] at this
  have hWeightDefectEqOne : weightDefect reducedWordWeight (exists_conjugating ε u (subsetWord S ^ m * r)) (exists_conjugating ε u r) = 1 := by
    rcases (weightDefect_bounded hC (exists_conjugating ε u r) (exists_conjugating ε u (subsetWord S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : weightDefect reducedWordWeight (exists_conjugating ε u r) (exists_conjugating ε u (subsetWord S ^ m * r)) = 1
    · exfalso
      have hPeriodic19 : ∀ k : ℕ, weightDefect reducedWordWeight (exists_conjugating ε u r) (exists_conjugating ε u (subsetWord S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact weight_defect_eq_one_trans hC ih ((hWeightDefect (k + 1)).trans hs1)
      have := hPeriodic19 N
      rw [weightDefect_antisymm hC, hNApply] at this
      omega
    by_cases hs0 : weightDefect reducedWordWeight (exists_conjugating ε u r) (exists_conjugating ε u (subsetWord S ^ m * r)) = 0
    · exfalso
      have heq : exists_conjugating ε u r = exists_conjugating ε u (subsetWord S ^ m * r) := by
        by_contra hNonzero
        rcases (hC d).unit _ _ hr1 hMulRNeOne hNonzero with h | h <;> omega
      have hPeriodic19 : ∀ k : ℕ, exists_conjugating ε u (subsetWord S ^ (m * k) * r) = exists_conjugating ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := cocycle_mul_congr_middle hW ε u (subsetWord S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [hPeriodic19, weight_defect_self2 hC] at hNApply
      omega
    rw [weightDefect_antisymm hC]
    omega
  have hChainStep := (hchain.2.2.1 m hm0).2
  have hCocycleEqOne := weight_defect_eq_one_trans hC hWeightDefectEqOne hChainStep
  have hfin := hconj (subsetWord S ^ m * r) (r * subsetWord S ^ m) (mul_mem (hPowMemSub m) hr) (hAdaptedMulPow r hoff)
    (mul_mem hr (hPowMemSub m)) hMulAdapted (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact hActInvPowEq)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact hCocycleEqOne

end ArithmeticCore.MilnorWood2.Monodromy.CocycleWeightDefect
