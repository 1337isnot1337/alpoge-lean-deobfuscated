/- Reading edition
Constructs a polynomial relation of bounded positive degree with bounded integer
polynomial coefficients and nonvanishing evaluated leading coefficient for an algebraic
element of bounded size.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_option_elim_eq_eval_two {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem option_equiv_left_pderiv_none2 {R σ : Type} [CommRing R] (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = Polynomial.derivative (optionEquivLeft R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul, mul_comm]
    | some i =>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul,
        pderiv_X_of_ne (Option.some_ne_none i), mul_comm]
theorem exists_bounded_relation_leading_ne_zero {G : ℕ → ℕ} (hT : QuantitativeInputs G) {K κ τ : Type} [Field K] [CharZero K]
    [Fintype κ] [Fintype τ] (y : τ → K) (hy : AlgebraicIndependent ℚ y) (M : ℕ)
    (hcard : Fintype.card κ + Fintype.card τ + 1 ≤ M) (Z : κ → K) (hDataZ : ∀ j, AlgOfSize2 M y (Z j)) (z : K)
    (hz : AlgOfSize2 M y z) (halg : IsAlgebraic (gen Z) z) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), 1 ≤ R.natDegree ∧ R.natDegree ≤ G M ∧ (∀ k, Bounded2 (G M) (R.coeff k)) ∧
      R.eval₂ (aeval Z).toRingHom z = 0 ∧ aeval Z R.leadingCoeff ≠ 0 := by
  classical
  have hStandard : Size2.RelativeSimpleRelationBound G := hT.1.2.2.2.1
  let E : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  have hc : E.StructuralData M Z := ⟨show Fintype.card τ ≤ M by omega, by omega, hDataZ⟩
  have hw : E.StructuralData M fun _ : Unit => z := ⟨show Fintype.card τ ≤ M by omega, by simp; omega, fun _ => hz⟩
  have hOneLe : ¬ AlgebraicIndependent (gen Z) fun _ : Unit => z := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h halg
  obtain ⟨P, hPb, hP0, i, hNatDegEq⟩ := hStandard E M κ Unit Z (fun _ => z) hc hw hOneLe
  let f : κ ⊕ Unit → Option κ := Sum.elim some fun _ => none
  have hfi : Function.Injective f := by rintro (a | a) (b | b) h <;> simp_all [f]
  let φ : MvPolynomial κ ℤ →+* K := (aeval Z).toRingHom
  have hRealization : ∀ Q : MvPolynomial (κ ⊕ Unit) ℤ,
      aeval (Sum.elim Z fun _ => z) Q = (optionEquivLeft ℤ κ (rename f Q)).eval₂ φ z := by
    intro Q
    have hFun : (fun o : Option κ => o.elim z Z) ∘ f = Sum.elim Z fun _ => z := by
      funext s
      cases s <;> rfl
    rw [← aeval_option_elim_eq_eval_two, aeval_rename, hFun]
  set p := optionEquivLeft ℤ κ (rename f P) with hp
  have hpz : p.eval₂ φ z = 0 := (hRealization P).symm.trans hP0
  have hzDist : (Polynomial.derivative p).eval₂ φ z ≠ 0 := by
    rw [hp, ← option_equiv_left_pderiv_none2, show (none : Option κ) = f (.inr i) from rfl, pderiv_rename hfi, ← hRealization]
    exact hNatDegEq
  set q := p.map φ with hq
  have hqc : ∀ k, q.coeff k = φ (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have hqPos2 : q ≠ 0 := by
    intro h
    apply hzDist
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hq, h]
    simp
  set d := q.natDegree with hd
  let R : Polynomial (MvPolynomial κ ℤ) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
  have hWeighted2 : ∀ k, R.coeff k = if k ≤ d then p.coeff k else 0 := by
    intro k
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have hMapEvalEq : R.map φ = q := by
    ext k
    rw [Polynomial.coeff_map, hWeighted2, hqc]
    split_ifs with hk
    · rfl
    · rw [map_zero, ← hqc]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hpd : φ (p.coeff d) ≠ 0 := by
    rw [← hqc]
    exact Polynomial.leadingCoeff_ne_zero.mpr hqPos2
  have hRAux : R.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hWeighted2]
      split_ifs
      · omega
      · rfl
    · simp only [hWeighted2, le_refl, ↓reduceIte]
      exact fun h => hpd (by rw [h, map_zero])
  have hBasicBound : 1 ≤ d := by
    by_contra h
    have hqCoeff : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hz' : q.eval z = 0 := by rw [hq, Polynomial.eval_map]; exact hpz
    rw [hqCoeff, Polynomial.eval_C] at hz'
    exact hqPos2 (by rw [hqCoeff, hz', map_zero])
  refine ⟨R, hRAux ▸ hBasicBound, ?_, fun k => ?_, ?_, ?_⟩
  · rw [hRAux]
    calc d ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = (rename f P).degreeOf none := natDegree_optionEquivLeft ℤ _
      _ ≤ (rename f P).totalDegree := degreeOf_le_totalDegree _ _
      _ ≤ G M := (hPb.rename f).1
  · rw [hWeighted2]
    split_ifs
    · exact (hPb.rename f).coeff_option_equiv_left k
    · exact bounded_zero _
  · rw [← Polynomial.eval_map, hMapEvalEq, hq, Polynomial.eval_map]
    exact hpz
  · simp only [Polynomial.leadingCoeff, hRAux, hWeighted2, le_refl, ↓reduceIte]
    exact hpd

end ArithmeticResults.LogCotangent2.FramePeriodReduction
