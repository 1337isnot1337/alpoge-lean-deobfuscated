/- Reading edition
Relates algebraic independence over algebraic extensions to independence over the
rationals and extracts a bounded integer polynomial relation for a constant from one
involving independent parameters.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.S.SpecializationOfBoundedAlgebraicTuples

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace RelationPolynomialBounds
open MvPolynomial ArithmeticCore.V.Vojta

theorem algebraicIndependent_iff_rat {E K n : Type} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] [Field K]
    [CharZero K] [Algebra E K] (x : n → K) : AlgebraicIndependent E x ↔ AlgebraicIndependent ℚ x :=
  ⟨fun h => h.restrictScalars (algebraMap ℚ E).injective, fun h => h.extendScalars E⟩

theorem independent_rat_of_gen_empty {K n : Type} [Field K] [CharZero K] {x : n → K}
    (h : AlgebraicIndependent (gen (Empty.elim : Empty → K)) x) : AlgebraicIndependent ℚ x :=
  h.restrictScalars (algebraMap ℚ _).injective

theorem exists_gen_empty_embedding (E K : Type) [Field E] [CharZero E] [Field K] [CharZero K] [Algebra E K] :
    ∃ ρ : gen (Empty.elim : Empty → K) →+* E, ∀ a, algebraMap E K (ρ a) = a := by
  have hb : gen (Empty.elim : Empty → K) = ⊥ := by simp [gen, Set.range_eq_empty]
  refine ⟨(algebraMap ℚ E).comp ((IntermediateField.botEquiv ℚ K).toRingHom.comp
    (IntermediateField.equivOfEq hb).toRingHom), fun a => ?_⟩
  have key : ((IntermediateField.equivOfEq hb a : (⊥ : IntermediateField ℚ K)) : K) = a := rfl
  set b := IntermediateField.equivOfEq hb a
  have hb' : (b : K) = algebraMap ℚ K (IntermediateField.botEquiv ℚ K b) := by
    conv_lhs => rw [← (IntermediateField.botEquiv ℚ K).symm_apply_apply b]
    rw [IntermediateField.botEquiv_symm]
    rfl
  rw [← key, hb']
  simp [eq_ratCast, b]

theorem bounded_rename_of_injective2 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem aeval_sumAlgEquiv_map {E K σ τ : Type} [CommRing E] [CommRing K] [Algebra E K] (v : σ → K) (w : τ → E)
    (Q : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval v (map ((aeval w : MvPolynomial τ ℤ →ₐ[ℤ] E) : MvPolynomial τ ℤ →+* E) (sumAlgEquiv ℤ σ τ Q)) =
      aeval (Sum.elim v fun t => algebraMap E K (w t)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem exceptional_of_alg_of_size_constant {E K τ : Type} [Field E] [Field K] [Algebra E K] {v : τ → K}
    (hWitness : AlgebraicIndependent E v) {c : E} {m : ℕ} (h : AlgOfSize2 m v (algebraMap E K c)) :
    Exceptional2 m fun _ : Unit => c := by
  classical
  obtain ⟨H, hHNonneg, hErrorBound, hVecAux⟩ := h
  let e : Option τ ≃ τ ⊕ Unit := Equiv.optionEquivSumPUnit τ
  set P := sumAlgEquiv ℤ τ Unit (rename e H) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, map_ne_zero_iff _ (sumAlgEquiv ℤ τ Unit).injective]
    exact (map_ne_zero_iff _ (rename_injective e e.injective)).2 hHNonneg
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hP0
  refine ⟨P.coeff d, hd, BoundedSpecialisation.bounded_coeff_sum_alg_equiv6 (bounded_rename_of_injective2 e.injective hErrorBound) d, ?_⟩
  have hVal2 : aeval v (map ((aeval fun _ : Unit => c : MvPolynomial Unit ℤ →ₐ[ℤ] E) : MvPolynomial Unit ℤ →+* E) P) = 0 := by
    rw [hP, aeval_sumAlgEquiv_map, aeval_rename]
    convert hVecAux using 3
    funext o
    cases o <;> rfl
  have h0 := congrArg (fun q => q.coeff d) (hWitness.eq_zero_of_aeval_eq_zero _ hVal2)
  rw [MvPolynomial.coeff_map] at h0
  simpa using h0

end RelationPolynomialBounds
end ArithmeticResults.LogCotangent2
