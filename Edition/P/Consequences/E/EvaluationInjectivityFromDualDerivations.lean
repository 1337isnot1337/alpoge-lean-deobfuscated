/- Reading edition
Proves polynomial evaluation is injective when derivations annihilate the coefficient
field and act on the evaluation coordinates by the Kronecker delta.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
open MvPolynomial

private theorem total_degree_pderiv_le_sub_one {σ R : Type} [CommSemiring R] (s : σ) (P : MvPolynomial σ R) :
    (pderiv s P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun e he => ?_
  have hmem : e + Finsupp.single s 1 ∈ P.support := by
    rw [mem_support_iff] at he ⊢
    intro h
    exact he (by rw [coeff_pderiv, h, zero_mul])
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem total_degree_zero_of_pderiv_zero {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (P : MvPolynomial σ R) (h : ∀ s, pderiv s P = 0) : P.totalDegree = 0 := by
  classical
  rw [totalDegree_eq_zero_iff]
  intro e he s
  by_contra hs
  have hle : Finsupp.single s 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
  have hc : (pderiv s P).coeff (e - Finsupp.single s 1) = 0 := by simp [h s]
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hNonzero : (((e - Finsupp.single s 1 : σ →₀ ℕ) s : ℕ) + 1 : R) ≠ 0 := Nat.cast_add_one_ne_zero _
  exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc).resolve_right hNonzero)

theorem eval2Hom_injective_of_dual_derivations {E F K : Type} [Field E] [CharZero E] [Field F] [Field K] [Algebra E F]
    [Algebra E K] (i : F →ₐ[E] K) {m : ℕ} (t : Fin m → K) (D : Fin m → Derivation E K K)
    (h0 : ∀ s a, D s (i a) = 0) (hδ : ∀ s s', D s (t s') = if s = s' then 1 else 0) :
    Function.Injective (eval₂Hom (i : F →+* K) t) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have chain : ∀ s P, D s (eval₂ (i : F →+* K) t P) = eval₂ (i : F →+* K) t (pderiv s P) := by
    intro s P
    induction P using MvPolynomial.induction_on with
    | C a => simp [h0]
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp =>
      rw [eval₂_mul, Derivation.leibniz, hp, pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, hδ,
        pderiv_X, Pi.single_apply]
      by_cases hsn : s = n
      · subst hsn; simp <;> ring
      · simp [hsn, Ne.symm hsn] <;> ring
  rw [injective_iff_map_eq_zero]
  intro P hP
  induction hd : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    have hP' : eval₂ (i : F →+* K) t P = 0 := hP
    have hDerivative : ∀ s, pderiv s P = 0 := by
      intro s
      by_contra hNonzero
      have hlt : (pderiv s P).totalDegree < d := by
        have h1 := total_degree_pderiv_le_sub_one s P
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h
          have hC := totalDegree_eq_zero_iff_eq_C.mp hd
          exact absurd (by rw [hC, pderiv_C]) hNonzero
        · omega
      exact hNonzero (ih _ hlt _ (by simpa [← chain, hP'] using (rfl : (0 : K) = 0)) rfl)
    have hC := totalDegree_eq_zero_iff_eq_C.mp (total_degree_zero_of_pderiv_zero P hDerivative)
    rw [hC] at hP' ⊢
    rw [eval₂_C] at hP'
    rw [(i : F →+* K).injective (hP'.trans (map_zero _).symm), C_0]

end ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
