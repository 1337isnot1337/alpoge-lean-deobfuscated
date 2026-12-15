/- Reading edition
Proves algebraicity from nonvanishing leading coefficients, transfers algebraic size
bounds to a new algebraic generating base under a transcendence bound, and shows
specialized projective points are independent of coordinate representatives.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial ArithmeticCore.V.Vojta

theorem eval_two_option_equiv_left_eq_aeval {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun h H

theorem isAlgebraic_of_aeval_option_zero {E K : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    {σ : Type} (y : σ → K) (hy : ∀ s, y s ∈ F) (x : K) (H : MvPolynomial (Option σ) ℤ)
    (hH : aeval (fun o : Option σ => o.elim x y) H = 0)
    (hl : aeval y (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0) : IsAlgebraic F x := by
  let f : MvPolynomial σ ℤ →+* F := (aeval fun s => (⟨y s, hy s⟩ : F)).toRingHom
  have hcomp : (algebraMap F K).comp f = (aeval y).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [f]) (fun s => by simp [f])
  have hlc : f (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0 := by
    intro h0
    apply hl
    have hfK : ∀ q, algebraMap F K (f q) = aeval y q := fun q => RingHom.congr_fun hcomp q
    rw [← hfK, h0, map_zero]
  refine ⟨(optionEquivLeft ℤ σ H).map f, fun h0 => hlc ?_, ?_⟩
  · rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hlc, h0, Polynomial.leadingCoeff_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval_two_option_equiv_left_eq_aeval, hH]

theorem aeval_int_ne_zero_of_algIndep {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    {σ : Type} {y : σ → K} (hy : AlgebraicIndependent E y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    aeval y p ≠ 0 := by
  have hz : AlgebraicIndependent ℤ y := hy.restrictScalars (algebraMap ℤ E).injective_int
  intro h0
  exact hp (algebraicIndependent_iff_injective_aeval.mp hz (h0.trans (map_zero _).symm))

theorem is_algebraic_adjoin_of_alg_of_size2 {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {σ : Type}
    {y : σ → K} (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, hHNonneg, -, hH⟩ := hx
  refine isAlgebraic_of_aeval_option_zero _ y (fun s => IntermediateField.subset_adjoin _ _ (Set.mem_range_self s)) x H hH ?_
  refine aeval_int_ne_zero_of_algIndep hy ?_
  rw [Ne, Polynomial.leadingCoeff_eq_zero]
  exact fun h => hHNonneg ((optionEquivLeft ℤ σ).injective (h.trans (map_zero _).symm))

theorem algOfSize_change_base2 {G : ℕ → ℕ} (hD : Size2.HasTranscendenceBound G) {F : Type} [Field F] [CharZero F] {σ τ : Type}
    [Fintype σ] [Fintype τ] {y : σ → F} (hy : AlgebraicIndependent ℚ y) {v : τ → F}
    {g : ℕ} (hσ : Fintype.card σ ≤ g) (hτ : Fintype.card τ + 1 ≤ g)
    (hvs : ∀ i, AlgOfSize2 g y (v i)) {x : F} (hx : AlgOfSize2 g y x)
    (hxa : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x) : AlgOfSize2 (G g) v x := by
  let B : IndependentParameterField := { K := F, τ := σ, y := y, indep := hy }
  have hFrameCond : B.StructuralData g (fun o : Option τ => o.elim x v) := by
    refine ⟨hσ, by simpa [Fintype.card_option] using hτ, ?_⟩
    rintro (_ | i)
    · exact hx
    · exact hvs i
  have hOneLe : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := fun h =>
    (AlgebraicIndependent.option_iff.mp h).2 (IntermediateField.isAlgebraic_adjoin_iff.mp hxa)
  exact hD B g (Option τ) _ hFrameCond hOneLe

theorem exists_nat_eval_ne_zero_le_total_degree {τ : Type} [Fintype τ] {a : MvPolynomial τ ℤ} (ha : a ≠ 0) :
    ∃ c : τ → ℕ, (∀ i, c i ≤ a.totalDegree) ∧ eval (fun i => (c i : ℤ)) a ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply ha
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset a
    (fun _ => (Finset.range (a.totalDegree + 1)).image (fun n : ℕ => (n : ℤ))) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree a i)
  · choose c hc using fun i => Finset.mem_image.mp (hx i)
    have hxc : x = fun i => (c i : ℤ) := funext fun i => (hc i).2.symm
    rw [hxc]
    exact h c fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc i).1)

theorem point_eq_of_compatible_reps {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {K L A : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [CommRing A] [Algebra k A]
    (i : A →ₐ[k] K) (hi : Function.Injective i) (φ : A →ₐ[k] L) {P : ω.RationalPoint2 K} {p p' : ω.RationalPoint2 L}
    (z z' : Fin (r + 1) → A) (hz : P.Has2 fun l => i (z l)) (hz' : P.Has2 fun l => i (z' l))
    (hp : p.Has2 fun l => φ (z l)) (hp' : p'.Has2 fun l => φ (z' l)) : p = p' := by
  obtain ⟨u, -, hzu⟩ := hz.exists_finite_approx_smul hz'
  have hrel : ∀ a b, z' a * z b = z' b * z a := by
    intro a b
    apply hi
    have ha := congrFun hzu a
    have hb := congrFun hzu b
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    rw [map_mul, map_mul, ha, hb]
    ring
  obtain ⟨b, hb⟩ : ∃ b, φ (z b) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp.ne_zero_of_ne_zero (funext h)
  have hSmulCompat : (fun l => φ (z' l)) = (φ (z' b) / φ (z b)) • fun l => φ (z l) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hb, ← map_mul, ← map_mul, hrel a b]
  have hNonzero : φ (z' b) / φ (z b) ≠ 0 := by
    intro h0
    apply hp'.ne_zero_of_ne_zero
    rw [hSmulCompat, h0, zero_smul]
  have hp'' := hp.smul hNonzero
  rw [← hSmulCompat] at hp''
  exact hp''.ext hp'

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
