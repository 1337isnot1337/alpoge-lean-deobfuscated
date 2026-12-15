/- Reading edition
Proves that products of automorphisms preserve a weak comparison defined by equality or
unit weight defect, then applies this to column data.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open Monodromy

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma weight_defect_swap_neg (hW : Order.CofinalWeight W δ) (a b : Γ) : Order.weightDefect W b a = -Order.weightDefect W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.weightDefect
  linarith

private lemma weight_defect_eq_one_trans2 (hW : Order.CofinalWeight W δ) {a b c : Γ} (hab : Order.weightDefect W a b = 1)
    (hbc : Order.weightDefect W b c = 1) : Order.weightDefect W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.weightDefect, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.weightDefect, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.weightDefect, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.weightDefect, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.weightDefect, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := weight_defect_swap_neg hW a b
    omega
  have key : Order.weightDefect W a c = Order.weightDefect W a b + Order.weightDefect W b c - Order.weightDefect W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.weightDefect
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma eq_or_defect_one_trans (hW : Order.CofinalWeight W δ) {a b c : Γ} (h1 : a = b ∨ Order.weightDefect W a b = 1)
    (h2 : b = c ∨ Order.weightDefect W b c = 1) : a = c ∨ Order.weightDefect W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (weight_defect_eq_one_trans2 hW h1 h2)

private lemma eq_or_defect_one_prod {G : Type} [Group G] (hW : Order.CofinalWeight W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.weightDefect W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.weightDefect W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact eq_or_defect_one_trans hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem column_product_fixed_consequence : ColorTwistStep := by
  intro hStep hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := hStep.branchData
  have hW := hStep.hNormal2
  have hN := hStep.hChain8
  have hF := hStep.hBranchChain2
  by_contra hClosed4
  obtain ⟨h, hOnDiag, hoff⟩ := hO d V ε (colorClass col i) v hClosed4
  have step : ∀ ψ : MulAut (Order.InvolutionGroup (d + 2)), (∃ col', Monotone col' ∧ isColorTwist col' m ψ) → ∀ g,
      exists_conjugating ε v g = exists_conjugating ε v (ψ g) ∨ Order.weightDefect Order.reducedWordWeight (exists_conjugating ε v g) (exists_conjugating ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', hColMono, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd hColMono hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have hWirtingerFix : exists_conjugating ε v (φ h) = exists_conjugating ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases eq_or_defect_one_prod (hC d) (exists_conjugating ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := weight_defect_swap_neg (hC d) (exists_conjugating ε v h) (exists_conjugating ε v (φ h))
        omega
  have hconj : ∀ g ∈ sub2 (colorClass col i),
      φ g = (Order.subsetWord (colorClass col i) ^ m)⁻¹ * g * Order.subsetWord (colorClass col i) ^ m := by
    intro g hg
    unfold sub2 at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : colorClass col j = colorClass col i := by
        simp only [colorClass, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [colorClass, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have hPowFixed : ∀ (y : Order.InvolutionGroup (d + 2)) (n : ℕ), walkEndpoint ε v y = v → walkEndpoint ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : walkEndpoint ε v (Order.subsetWord (colorClass col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact hPowFixed _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have hMulPow : ∀ g, exists_conjugating ε v (Order.subsetWord (colorClass col i) ^ m * g) =
      exists_conjugating ε v (Order.subsetWord (colorClass col i) ^ m) * exists_conjugating ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (colorClass col i) v h hOnDiag hoff m m hm hx ?_
  rw [hMulPow, ← hWirtingerFix, hconj h hOnDiag, ← hMulPow]
  congr 1
  group

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
