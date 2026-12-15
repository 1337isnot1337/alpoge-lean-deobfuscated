/- Reading edition
Combines monotonicity of marked height bounds and system sizes with estimates for iterated
growth functions to obtain the uniform marked height assembly.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

open NumberField Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Cone Genus2

private theorem marked_height_at_mono (hFacts : ArithmeticModel.FinitePlaceFacts) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : MarkedHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : MarkedHeightAt2 g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (hFacts.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem size_mono36 {Q : System} {s s' : ℕ} (h : Q.Size2 s) (hs : s ≤ s') : Q.Size2 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 s P → Bounded2 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem lt_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem pow_le_growth {G : ℕ → ℕ} (hG : Good G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem add_le_iterate {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem iterate_mono_of_lt {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem add_ninety_nine_le_jump {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 99 ≤ jump2 G b := by
  have h₁ := add_le_iterate (lt_growth hG) b (G^[99] b)
  have h₂ := add_le_iterate (lt_growth hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem jump_mono {G : ℕ → ℕ} (hG : Good G) : Monotone (jump2 G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (iterate_mono_of_lt (lt_growth hG) ((hG.1.iterate 99) h) b')

private theorem growth_jump_le_jump_jump {G : ℕ → ℕ} (hG : Good G) {g s : ℕ} (hg : g ≤ s) :
    G (jump2 G s) + jump2 G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ jump2 (jump2 G) s := by
  have inc := lt_growth hG
  have hJs := add_ninety_nine_le_jump hG s
  set J := jump2 G s with hIndexJ
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact pow_le_growth hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact pow_le_growth hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := pow_le_growth hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := pow_le_growth hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have hG2Bound : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := pow_le_growth hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (jump2 G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have isSymmetric_mul_self : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (pow_le_growth hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ hG2Bound
      _ ≤ G G₂ := isSymmetric_mul_self
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ jump2 G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := add_le_iterate inc J 99
    exact iterate_mono_of_lt inc (by omega) J
  have hJumpLe : jump2 G J ≤ jump2 (jump2 G) s := by
    show (jump2 G)^[2] s ≤ (jump2 G)^[(jump2 G)^[99] s] s
    have hJumpGt : ∀ b, b < jump2 G b := fun b => by have := add_ninety_nine_le_jump hG b; omega
    have := add_le_iterate hJumpGt s 99
    exact iterate_mono_of_lt hJumpGt (by omega) s
  exact three.trans (four.trans hJumpLe)

theorem uniform_marked_height_assembly : UniformMarkedHeightReduction := by
  intro hFieldArith universalPoly hAddLaws forms hIntermediate9 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ jump2 G s := by have := add_ninety_nine_le_jump hG s; omega
  have h := hIntermediate9 g n (jump2 G s) (1 / ((jump2 G s : ℕ) + 1)) (G (jump2 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := universalPoly G (jump2 G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (size_mono36 size (jump_mono hG hgn)) (hAddLaws g n S Q co cell pos hQ)
      (forms g n S Q co cell pos hQ)⟩
  refine marked_height_at_mono hFieldArith.hFacts h le (by gcongr) ?_
  exact_mod_cast growth_jump_le_jump_jump hG hg

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
