/- Reading edition
Combines bounded point equations with estimates comparing genus and marked presentation
bounds to construct integer polynomial equations characterizing marked form coordinates.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

private theorem monotone_ex3 : Monotone Genus2.ex := fun a b h => by
  simp only [Genus2.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_iterate_ex (d y : ℕ) : y ≤ Genus2.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [Genus2.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_le_iterate_ex2 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : Genus2.ex^[i] b ≤ Genus2.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (monotone_ex3.iterate i hb).trans (le_iterate_ex d _)

private theorem genus_bounds_le_marked_bound (g n : ℕ) (hg : 0 < g) :
    (n + 1) * Genus2.genusBound2 g ≤ markedPresentationBound g n ∧ 2 * Genus2.genusBound2 g ≤ markedPresentationBound g n := by
  have hH : Genus2.genusBound2 g ≤ Genus2.genusBound2 (g + n) := by
    simp only [Genus2.genusBound2]
    exact iterate_ex_le_iterate_ex2 (iterate_ex_le_iterate_ex2 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ Genus2.genusBound2 (g + n) := by
    simp only [Genus2.genusBound2]
    exact le_iterate_ex _ _
  have hex : Genus2.ex (Genus2.genusBound2 (g + n)) ≤ markedPresentationBound g n := by
    simpa [markedPresentationBound] using iterate_ex_le_iterate_ex2 (i := 1) (j := 3) (by norm_num) (le_refl (Genus2.genusBound2 (g + n)))
  have hsq : (Genus2.genusBound2 (g + n) + 2) * (Genus2.genusBound2 (g + n) + 2) ≤ Genus2.ex (Genus2.genusBound2 (g + n)) := by
    simp only [Genus2.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem bounded_marked_form_equations : MarkedFormEquationReduction := by
  intro points values g n N S co hg hS hCoInj hrange
  classical
  let B := Genus2.coordinateBox g
  let enumB : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have hEnumInjective : Function.Injective enumB := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have hRangeEq : Set.range enumB = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [enumB]⟩
  have hCoSurj : ∀ q, q ∈ coordinateBox g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have hCoMem : ∀ k, co k ∈ coordinateBox g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (enumB k) := fun k =>
    hCoSurj _ (by simp only [coordinateBox, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => hCoSurj _ (by simp [coordinateBox]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have hbZero : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, hEZeroSpec2, hE0Spec⟩ := points.point g B.card S enumB hg hS hEnumInjective hRangeEq
  obtain ⟨E₁, hE1Mem, hE1Eq⟩ := values g B.card S enumB hg hS hEnumInjective hRangeEq
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (Genus2.genusBound2 g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have hIterBound : ∀ t, Bounded2 (2 * Genus2.genusBound2 g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, hRunSpec, -⟩ :=
        polynomial_bound_properties2 (Fin B.card) (Fin N) (Genus2.genusBound2 g) 0 (E₀ r) 0
      exact (polynomial_bound_properties2 (Fin N) (Fin N) _ (2 * Genus2.genusBound2 g) _ 0).1 (by omega) (hRunSpec (hEZeroSpec2 r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRunBound, -⟩ :=
        polynomial_bound_properties2 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (Genus2.genusBound2 g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := polynomial_bound_properties2 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, Bounded2 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := hRunBound (hE1Mem r) (σ i) hσ
      exact (polynomial_bound_properties2 _ (Fin N) _ (2 * Genus2.genusBound2 g) _ 0).1 (by omega) this
  have hEncode : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (Genus2.genusBound2 g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have hModelEval : ∀ (L : Type) [Field L] (M : PointedFiltration L g n) (x : Fin N → L), M.coordinate9 ∘ co = x →
      x ∘ a = M.toSaturatedFiltration.coordValue3 enumB := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [PointedFiltration.coordinate9, Genus2.SaturatedFiltration.coordValue3, ha]
  have hModelSpec : ∀ (L : Type) [Field L] (M : PointedFiltration L g n) (x : Fin N → L), M.coordinate9 ∘ co = x → M.IsStandard →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [hbZero i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, hxEq⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [PointedFiltration.coordinate9, hxEq]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : PointedFiltration L g n, M.IsForm2 S ∧ M.coordinate9 ∘ co = x := by
    intro L _ _ x
    simp only [hEncode]
    constructor
    · intro hx
      obtain ⟨C, hC, hCEq⟩ := (hE0Spec L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, IsPoint2 C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (hE1Eq L C _ hC).1 fun r => by rw [hCEq]; exact hx (some i, r)
      choose p hp hCoeff22 using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := hCoMem k
      rcases hxEq : co k with q | ⟨i, j⟩
      · rw [hxEq] at hk
        simp only [coordinateBox, Finset.inl_mem_disjSum] at hk
        have hq : enumB (B.equivFin ⟨q, hk⟩) = q := by simp [enumB]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := hCoInj (by rw [ha, hq, hxEq])
        have := congrFun hCEq (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, Genus2.SaturatedFiltration.coordValue3, hq] at this
        simp [PointedFiltration.coordinate9, hxEq, this]
      · rw [hxEq] at hk
        simp only [coordinateBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', hHeightEq⟩ := hb1 i ⟨j, by omega⟩ hj
        have hKEq : k' = k := hCoInj (by rw [hHeightEq, hxEq])
        have := hCoeff22 i ⟨j, by omega⟩
        rw [hk', hKEq] at this
        simp [PointedFiltration.coordinate9, hxEq, this]
    · rintro ⟨M, hM, hMEval⟩ ⟨_ | i, r⟩
      · exact (hE0Spec L (x ∘ a)).2 ⟨M.toSaturatedFiltration, hM.1, (hModelEval L M x hMEval).symm⟩ r
      · simp only [Option.elim_some]
        rw [hModelEval L M x hMEval]
        exact (hE1Eq L M.toSaturatedFiltration _ hM.1).2 ⟨M.val i, hM.2.2 i, hModelSpec L M x hMEval hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (Genus2.genusBound2 g))
  have hcard : Fintype.card (Option (Fin n) × Fin (Genus2.genusBound2 g)) ≤ markedPresentationBound g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (genus_bounds_le_marked_bound g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (Genus2.genusBound2 g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (polynomial_bound_properties2 (Fin N) (Fin N) _ _ _ 0).1 (genus_bounds_le_marked_bound g n hg).2 (hIterBound _)
    · exact (polynomial_bound_properties2 (Fin N) (Fin N) (markedPresentationBound g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
