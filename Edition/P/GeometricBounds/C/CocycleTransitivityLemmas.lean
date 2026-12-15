/- Reading edition
Derives vanishing on diagonals and identities, antisymmetry, and transitivity of the value
one for a structured integer cocycle, then assembles a translation property for adapted
elements.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

open Filter

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma cocycle_self_eq_zero2 (hW : CofinalWeight W δ) (g : Γ) : weightDefect W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [weightDefect, inv_mul_cancel]
  omega

private lemma weightDefect_one_left (hW : CofinalWeight W δ) (g : Γ) : weightDefect W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [weightDefect, inv_one, one_mul]
  omega

private lemma cocycle_one_right (hW : CofinalWeight W δ) (g : Γ) : weightDefect W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [weightDefect, mul_one]
  omega

private lemma weightDefect_swap2 (hW : CofinalWeight W δ) (g h : Γ) : weightDefect W h g = -weightDefect W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [weightDefect]
  omega

private lemma cocycle_trans_eq_one (hW : CofinalWeight W δ) {a b c : Γ} (hab : weightDefect W a b = 1)
    (hbc : weightDefect W b c = 1) : weightDefect W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [weightDefect_one_left hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [cocycle_one_right hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [cocycle_self_eq_zero2 hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [cocycle_self_eq_zero2 hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : weightDefect W a c = weightDefect W a b + weightDefect W b c - weightDefect W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [weightDefect, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [cocycle_self_eq_zero2 hW, inv_mul_cancel, cocycle_one_right hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have hMulNe : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 hMulNe with h' | h' <;> omega

end Orientation

private lemma coxeterElement_mem_parabolic {d : ℕ} (S : Finset (Fin d)) : subsetWord S ∈ sub2 S := by
  unfold subsetWord wordProduct2 sub2
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem cocycle_adapted_translation : chainImpliesPowerSeparation := by
  intro hBaseInput hStepBound hchain d V _ _ ε S v h hS hoff r r' hr hrRel
  have hW := hBaseInput d
  obtain ⟨-, hStepSpec, hQuotientCoords, -, hmul⟩ := hStepBound d V ε v
  have hSFacts := coxeterElement_mem_parabolic S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, hChainA, hChainB, -⟩ := hch h hS hoff
  have hD : ∀ g, exists_conjugating ε v (subsetWord S ^ r * g) = exists_conjugating ε v (subsetWord S ^ r) * exists_conjugating ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, hrRel]
  have hSquareIter : ∀ k : ℕ, walkEndpoint ε v (subsetWord S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using hStepSpec
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, hrRel]
  have hS' : subsetWord S ^ r * h ∈ sub2 S := mul_mem (pow_mem hSFacts r) hS
  have hScaledProp : NotInPowerOrbit ε S v (subsetWord S ^ r * h) := by
    intro n heq
    have e : subsetWord S ^ n = subsetWord S ^ r * subsetWord S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, hLast⟩ := hch _ hS' hScaledProp
  have hx0 : exists_conjugating ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, hQuotientCoords] at this
  have hx1 : exists_conjugating ε v (subsetWord S ^ r * h) ≠ 1 := by
    have := hScaledProp 0
    rwa [zpow_zero, hQuotientCoords] at this
  have hShiftNe : exists_conjugating ε v (subsetWord S ^ r * h) ≠ exists_conjugating ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S ^ (r * k) * h))
      (exists_conjugating ε v (subsetWord S ^ (r * (k + 1)) * h)) = weightDefect reducedWordWeight (exists_conjugating ε v h) (exists_conjugating ε v (subsetWord S ^ r * h)) := by
    intro k
    have := hLast h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact hSquareIter k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have hPairingOne : weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S ^ r * h)) (exists_conjugating ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 hShiftNe with h1 | h1
    · exact h1
    · exfalso
      have hlt : weightDefect reducedWordWeight (exists_conjugating ε v h) (exists_conjugating ε v (subsetWord S ^ r * h)) = 1 := by
        rw [weightDefect_swap2 hW] at h1; omega
      have hPairingOne2 : ∀ k : ℕ, weightDefect reducedWordWeight (exists_conjugating ε v h) (exists_conjugating ε v (subsetWord S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact cocycle_trans_eq_one hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hChainB h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := hPairingOne2 N
      rw [weightDefect_swap2 hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, cocycle_self_eq_zero2 hW] at hPairingOne
    omega
  · have h2 := (hChainA r' hr').2
    rw [← heq, weightDefect_swap2 hW] at h2
    omega

end ArithmeticCore.MilnorWood2.Monodromy
