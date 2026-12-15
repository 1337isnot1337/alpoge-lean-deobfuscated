/- Reading edition
Shows that a vector annihilating the differentials of suitable defining equations
annihilates every polynomial relation when the chosen free coordinates satisfy algebraic
independence hypotheses.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace orthogonalCore
open MvPolynomial ArithmeticCore.V.Vojta

theorem tangent_annihilates_all_relations {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (hDataZ : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (hRAux : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_of_independent (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have hDZero : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have hDAux2 : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact hDZero i) (hDataZ j)
  have hAuxiliary2 : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact hDAux2 j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := k) (K := L) D hAuxiliary2
  have hXAux5 : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [hWitness, hDX l hl]
    have h1 := FieldDerivations.map_aeval_of_intertwining v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [hWitness, hDX j hj, sub_self, mul_zero]
      · rw [hRAux l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := FieldDerivations.map_aeval_of_intertwining v X p
  rw [hp, map_zero] at h
  simpa [hXAux5, smul_eq_mul] using h.symm

end orthogonalCore
end ArithmeticResults.LogCotangent2
