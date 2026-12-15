/- Reading edition
Combines intertwiner and twisted commutator hypotheses to construct ⌊p^(1/4)/3⌋ compatible
matrices between elliptic translates, with no pair of opposite matrices, for primes p ≥
1000.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3
public import P.Consequences.S.SmallDeterminantCompatibilityConditionsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma affineCompatible_of_smul (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : IsMobiusTransform g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hIm := congrArg Complex.im h0
    have hRe := congrArg Complex.re h0
    simp at hIm hRe
    have hc : g 1 0 = 0 := by
      rcases hIm with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hRe
    have hDetOne12 := g.2
    rw [Matrix.det_fin_two] at hDetOne12
    simp [hc, hd] at hDetOne12
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma affineCompatible_smul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h : IsMobiusTransform X τ₁ τ₂) (k : ℤ)
    (hDetOne12 : 0 < (k • X).det) : IsMobiusTransform (k • X) τ₁ τ₂ := by
  refine ⟨hDetOne12, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

private lemma exists_finset_compatible_multiples {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : IsMobiusTransform X₀ τ₁ τ₂)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 3 → IsSmallModularWitness ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s := by
  set n := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊
  have hMultiples : ∀ k ∈ Finset.Icc 1 n, IsSmallModularWitness ψ ((k : ℤ) • X₀) := by
    intro k hkIcc
    rw [Finset.mem_Icc] at hkIcc
    exact hk k hkIcc.1 (le_trans (Nat.cast_le.2 hkIcc.2) (Nat.floor_le (by positivity)))
  have hXNeZero : ∀ k ∈ Finset.Icc 1 n, X₀ ≠ 0 := by
    intro k hk h0
    exact (hMultiples k hk).1 (by simp [h0])
  refine ⟨(Finset.Icc 1 n).image fun k : ℕ => (k : ℤ) • X₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro k hk k' _ e
    have := smul_left_injective ℤ (hXNeZero k hk) e
    exact_mod_cast this
  · intro X hXs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hXs
    refine ⟨hMultiples k hk, affineCompatible_smul hX _ (hMultiples k hk).2.1, ?_⟩
    intro hm
    obtain ⟨k', hk', e⟩ := Finset.mem_image.1 hm
    have hsum : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, e, neg_add_cancel]
    rcases smul_eq_zero.1 hsum with h | h
    · rw [Finset.mem_Icc] at hk
      omega
    · exact hXNeZero k hk h

end Helpers

theorem exists_elliptic_compatible_matrices (hIntertwiner : intertwinerCompatibleMultiples) (hTwisted : twistedCommutatorCompatibleMultiples)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (c : ℕ) {g₁ g₂ U₁ U₂ : SL(2, ℤ)}
    (hU₁ : U₁ • ellipticReferencePoint c = ellipticReferencePoint c) (hU₂ : U₂ • ellipticReferencePoint c = ellipticReferencePoint c)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hM : ∀ s : ZMod p, (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1)
    (hCompat93 : IntertwinesOrScalesTracelessPart ψ ((g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) ((g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p)))
    (hg : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) = (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ ∨ g₁ = g₂) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      IsSmallModularWitness ψ X ∧ IsMobiusTransform X (g₁ • ellipticReferencePoint c) (g₂ • ellipticReferencePoint c) ∧ -X ∉ s := by
  have hThreeLtRoot : (3 * ((1 : ℕ) : ℝ)) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_one, mul_one]
    have hEightyOneLtP : (81 : ℝ) < p := by exact_mod_cast (by omega : 81 < p)
    calc (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by norm_num) hEightyOneLtP (by norm_num)
  have hfix : ∀ g U : SL(2, ℤ), U • ellipticReferencePoint c = ellipticReferencePoint c →
      IsMobiusTransform (g * U * g⁻¹).1 (g • ellipticReferencePoint c) (g • ellipticReferencePoint c) := fun g U hU =>
    affineCompatible_of_smul _ (by rw [mul_smul, mul_smul, inv_smul_smul, hU])
  have hDetOne12 : ∀ g U : SL(2, ℤ), (g * U * g⁻¹).1.det = ((1 : ℕ) : ℤ) := fun g U => by
    rw [Nat.cast_one]
    exact Matrix.SpecialLinearGroup.det_coe _
  have hScalarMap : ∀ s : ℤ, (s • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) =
      (s : ZMod p) • 1 := by
    intro s
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hNotScalarOne : ∀ s : ℤ, (g₁ * U₁ * g₁⁻¹).1 ≠ s • 1 := by
    intro s hs
    apply hM s
    rw [hs, hScalarMap]
  have hdψ : IsUnit ψ.det := isUnit_iff_ne_zero.2 hψ
  by_cases h1 : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) =
      (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ
  ·
    have hNotScalarTwo : ∀ s : ℤ, (g₂ * U₂ * g₂⁻¹).1 ≠ s • 1 := by
      intro s hs
      apply hM s
      rw [hs, hScalarMap, Matrix.smul_mul, Matrix.one_mul] at h1
      calc (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)
          = ψ⁻¹ * (ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdψ, Matrix.one_mul]
        _ = (s : ZMod p) • 1 := by rw [h1, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdψ]
    obtain ⟨X₀, hScalarMultiple, hk⟩ := hIntertwiner p 1 hThreeLtRoot _ _ (hDetOne12 g₁ U₁) (hDetOne12 g₂ U₂) hNotScalarOne hNotScalarTwo _ _
      (hfix g₁ U₁ hU₁) (hfix g₂ U₂ hU₂) ψ hψ h1
    exact exists_finset_compatible_multiples hScalarMultiple fun k hkMem14 hkExtra =>
      hk k hkMem14 (by rwa [Nat.cast_one, mul_one])
  ·
    obtain ⟨scalarC, c', hc'⟩ := hCompat93.resolve_left h1
    obtain rfl := hg.resolve_left h1
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    set T := (2 : ZMod p) • ψ - ψ.trace • 1 with hT
    have hPsiDecomp : ψ = ((2 : ZMod p)⁻¹ * ψ.trace) • 1 + (2 : ZMod p)⁻¹ • T := by
      rw [hT, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]
      abel
    have hc1 : c' ≠ 1 := by
      rintro rfl
      apply h1
      rw [← scalarC, hPsiDecomp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hc', one_smul]
    have hTraceZero : ((2 : ZMod p)⁻¹ • T).trace = 0 := by
      rw [hT]
      simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      ring
    have hConjMul : (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ((2 : ZMod p)⁻¹ • T) =
        c' • ((2 : ZMod p)⁻¹ • T * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
      rw [Matrix.mul_smul, hc', Matrix.smul_mul, smul_comm]
    obtain ⟨hScalarMultiple, hk⟩ := hTwisted p 1 hThreeLtRoot _ (hDetOne12 g₁ U₁) hNotScalarOne _ (hfix g₁ U₁ hU₁) _ c' hTraceZero hc1 hConjMul
      ((2 : ZMod p)⁻¹ * ψ.trace)
    refine exists_finset_compatible_multiples hScalarMultiple fun k hkMem14 hkExtra => ?_
    have := hk k hkMem14 (by rwa [Nat.cast_one, mul_one])
    rwa [← hPsiDecomp] at this

end ArithmeticResults
