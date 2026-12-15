/- Reading edition
Shows that adjoining a base field constant preserves polynomial specialisation and that
valuation subrings containing ℚ contain the image of every algebraic extension of ℚ.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem map_aeval_int {τ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (v : τ → A)
    (f : MvPolynomial τ ℤ) : g (aeval v f) = aeval (g ∘ v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem specialises_with_constant {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (c : E) {ξ : n → Ω} {x : n → E}
    (h : SpecializesPolynomialRelations E ξ x) :
    SpecializesPolynomialRelations E (fun i : Option n => i.elim (algebraMap E Ω c) ξ) fun i => i.elim c x := by
  intro q hq
  have key : ∀ (L : Type) [Field L] [Algebra E L] (y : n → L),
      aeval y (bind₁ (fun i : Option n => i.elim (C c) X) q) = aeval (fun i : Option n => i.elim (algebraMap E L c) y) q := by
    intro L _ _ y
    rw [aeval_bind₁]
    refine congrArg (fun g => aeval g q) (funext fun i => ?_)
    cases i <;> simp
  have h1 := h _ ((key Ω ξ).trans hq)
  rw [key E x] at h1
  simpa using h1

theorem specialises_of_common_coordinates {E Ω F ι : Type} [Field E] [Field Ω] [Algebra E Ω] [Field F] [Algebra F E]
    (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (t : ι → Ω) (ht : ∀ i, t i ∈ A) (s : ι → F)
    (hs : ∀ i, φ ⟨t i, ht i⟩ = algebraMap F E (s i)) : Specialises2 t s := by
  intro f hf
  let t' : ι → A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' f : A) : Ω) = aeval t f := map_aeval_int A.val.toRingHom t' f
  have h1 : aeval t' f = 0 := by
    apply Subtype.ext
    rw [e, hf]
    simp
  have h2 : algebraMap F E (aeval s f) = φ (aeval t' f) := by
    rw [map_aeval_int (algebraMap F E) s f, show φ (aeval t' f) = (φ : A →+* E) (aeval t' f) from rfl,
      map_aeval_int]
    exact congrArg (fun g => aeval g f) (funext fun i => (hs i).symm)
  rw [h1, map_zero] at h2
  exact (map_eq_zero _).1 h2

theorem alg_of_size_algebra_map_sum_left {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : AlgOfSize2 m u x) : AlgOfSize2 m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem algebra_map_mem_of_algebraic_rat {E Ω : Type} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] [Field Ω] [Algebra E Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : ℚ, (c : Ω) ∈ O) (c : E) : algebraMap E Ω c ∈ O := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  obtain ⟨N, hN, hint⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  have h2 : IsIntegral O (algebraMap E Ω (N • c)) := (hint.algebraMap (B := Ω)).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have hmem : algebraMap E Ω (N • c) ∈ O := by
    rw [← hy]
    exact y.2
  have hScalarAux3 : (N : Ω) ≠ 0 := by
    rw [← map_intCast (algebraMap E Ω)]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.2 hN)
  have e : algebraMap E Ω c = (((N : ℚ)⁻¹ : ℚ) : Ω) * algebraMap E Ω (N • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast]
    push_cast
    rw [inv_mul_cancel_left₀ hScalarAux3]
  rw [e]
  exact mul_mem (hO _) hmem

theorem eval₂_map {A B κ : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : κ → A) (R : Polynomial (MvPolynomial κ ℤ))
    (c : A) (h : R.eval₂ (aeval u).toRingHom c = 0) : R.eval₂ (aeval (f ∘ u)).toRingHom (f c) = 0 := by
  have e : f.comp (aeval (R := ℤ) u).toRingHom = (aeval (R := ℤ) (f ∘ u)).toRingHom := by
    ext p <;> simp
  have h1 := congrArg f h
  rwa [map_zero, Polynomial.hom_eval₂, e] at h1

end ArithmeticResults.LogCotangent2.CosetListReduction
