/- Reading edition
Defines a logarithmic Jacobian height inequality and constructs polynomial equations with
nonzero diagonal derivatives for coordinates integral over a field of independent
parameters.
-/

import P.Siegel.S.ShearingRootsIntoBoundedModels

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open MvPolynomial NumberField Siegel2.FrobeniusProjectiveFiltration

def IsImplicitTangentFrame {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0
open Classical in
def adjustedPlaceLogSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
def hFixed7 {F : Type} [Field F] (y : F) : Fin 3 → F := ![y, 1 + y, 1 + y⁻¹]
def coordinateTransformDerivatives {F : Type} [Field F] (y : F) : Fin 3 → F := ![1, 1, -(y ^ 2)⁻¹]
def base_scale_input {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι × Fin 3) : F :=
  (Matrix.of fun s t => v s (I t).1 * coordinateTransformDerivatives (x (I t).1) (I t).2 / hFixed7 (x (I t).1) (I t).2).det
def LogJacobianHeightBound : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ε : ℝ), 0 < ε → ∃ (𝓗 : Set (MvPolynomial σ ℤ)) (C : ℝ), 𝓗.Finite ∧ 0 ∉ 𝓗 ∧
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsImplicitTangentFrame ρ x v →
    (∃ H ∈ 𝓗, aeval (x ∘ .inl) H = 0) ∨ ∀ (a : InfinitePlace F → σ → (σ ⊕ ν) × Fin 3)
      (b : FinitePlace F → σ → (σ ⊕ ν) × Fin 3), (∀ w, base_scale_input x v (a w) ≠ 0) → (∀ w, base_scale_input x v (b w) ≠ 0) →
      adjustedPlaceLogSum (base_scale_input x v) (fun I s => hFixed7 (x (I s).1) (I s).2) a b ≤ ε * ∑ l, Height.logHeight₁ (x l) +
        Module.finrank ℚ F * (C * (Real.log |(discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

theorem right_independent_of_basis_change {F G ι : Type} [Field F] [Field G] [Algebra F G] [Finite ι] (y : ι → G) : ∃ (n : ℕ) (I : Fin n → ι),
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range y)) = n ∧ AlgebraicIndependent F (y ∘ I) ∧
      ∀ j, IsAlgebraic (Algebra.adjoin F (Set.range (y ∘ I))) (y j) := by
  let A := IntermediateField.adjoin F (Set.range y)
  let y' : ι → A := fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : IntermediateField.adjoin F (Set.range y') = ⊤ := IntermediateField.lift_injective A (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range y')) A := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun a => isAlgebraic_algebraMap (⟨a, top ▸ trivial⟩ : IntermediateField.adjoin F (Set.range y'))⟩
  obtain ⟨t, h1, ht⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.range y')
  have : Finite t := ((Set.finite_range y').subset h1).to_subtype
  choose I hI using fun k => h1 ((Finite.equivFin t).symm k).2
  have hb : IsTranscendenceBasis F (y' ∘ I) := by
    rw [show y' ∘ I = Subtype.val ∘ (Finite.equivFin t).symm from funext hI]; exact ht.comp_equiv _
  have hi : AlgebraicIndependent F (y ∘ I) := hb.1.map' (f := A.val) Subtype.val_injective
  refine ⟨_, I, by rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin], hi, fun j => by_contra fun hn => ?_⟩
  refine (hb.1.option_iff_transcendental (y' j)).1 (AlgebraicIndependent.of_comp A.val ?_)
    (hb.isAlgebraic.isAlgebraic _)
  convert (hi.option_iff_transcendental (y j)).2 hn using 1
  funext o; cases o <;> rfl

variable {G : Type} [Field G]

theorem exists_finite_adjoin_coefficients (k₀ : Subfield G) (s : Set G) {a : G} (h : a ∈ Algebra.adjoin k₀ s) :
    ∃ c : Finset G, (∀ x ∈ c, x ∈ k₀) ∧ ∀ A : Subring G, (∀ x ∈ c, x ∈ A) → (∀ x ∈ s, x ∈ A) → a ∈ A := by
  classical
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, by simp, fun A _ h => h x hx⟩
  | algebraMap x => exact ⟨{x.1}, by simp, fun A h _ => h _ (Finset.mem_singleton_self _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨c, a, b⟩, c', a', b'⟩ := And.intro hx hy
    exact ⟨c ∪ c', Finset.forall_mem_union.2 ⟨a, a'⟩, fun A h h' =>
      add_mem (b A (Finset.forall_mem_union.1 h).1 h') (b' A (Finset.forall_mem_union.1 h).2 h')⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨c, a, b⟩, c', a', b'⟩ := And.intro hx hy
    exact ⟨c ∪ c', Finset.forall_mem_union.2 ⟨a, a'⟩, fun A h h' =>
      mul_mem (b A (Finset.forall_mem_union.1 h).1 h') (b' A (Finset.forall_mem_union.1 h).2 h')⟩

theorem isIntegral_of_integral_coeff_root {K : Type} [Field K] [Algebra K G] {p : Polynomial G} (p0 : p ≠ 0) (hp : ∀ k, IsIntegral K (p.coeff k))
    {a : G} (h : p.eval a = 0) : IsIntegral K a := by
  have l := Polynomial.leadingCoeff_ne_zero.2 p0
  refine (mem_all_valuation_iff_integral (algebraMap K G)).2 fun O hO => mem_of_monic_root3 O (Polynomial.monic_mul_leadingCoeff_inv p0) (fun k => ?_)
    (by rw [Polynomial.eval_mul, h, zero_mul])
  rw [Polynomial.coeff_mul_C]
  exact (mem_all_valuation_iff_integral (algebraMap K G)).1 ((hp k).mul (hp _).inv) O hO

theorem transportModel [CharZero G] (k₀ : Subfield G) {ν : Type} [Fintype ν] (ξ : ν → G) {ρ : ℕ}
    (h : Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range ξ)) = ρ) : ∃ (n : ℕ) (I : Fin ρ → ν) (c : Fin n → G),
    (∀ i, c i ∈ k₀) ∧ AlgebraicIndependent ℚ (Sum.elim (ξ ∘ I) c) ∧ ∀ j, IsIntegral (baseKernel (Sum.elim (ξ ∘ I) c)) (ξ j) := by
  classical
  obtain ⟨ρ', I, e, hi, ha⟩ := right_independent_of_basis_change (F := k₀) ξ
  obtain rfl : ρ' = ρ := by exact_mod_cast e.symm.trans h
  choose p p0 hp using ha
  choose c c1 c2 using fun j k => exists_finite_adjoin_coefficients k₀ _ ((p j).coeff k).2
  let C : Finset G := Finset.univ.biUnion fun j => (p j).support.biUnion (c j)
  have hMemK0 : ∀ x : C, x.1 ∈ k₀ := fun x => by
    obtain ⟨j, -, h⟩ := Finset.mem_biUnion.1 x.2
    obtain ⟨k, -, h⟩ := Finset.mem_biUnion.1 h
    exact c1 j k _ h
  obtain ⟨n, J, -, hj, hb⟩ := right_independent_of_basis_change (F := ℚ) (Subtype.val : C → G)
  refine ⟨n, I, _, fun i => hMemK0 (J i), hj.sumElim_of_tower (S := k₀) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨_, hMemK0 (J i)⟩, rfl⟩) hi,
    fun j => isIntegral_of_integral_coeff_root ((Polynomial.map_ne_zero_iff (f := algebraMap _ G) Subtype.val_injective).2 (p0 j)) (fun k => ?_)
      (by rw [Polynomial.eval_map_algebraMap, hp])⟩
  rw [Polynomial.coeff_map]
  by_cases hk : k ∈ (p j).support
  · refine (mem_all_valuation_iff_integral (algebraMap _ G)).2 fun O hO => c2 j k O.toSubring (fun x hx => ?_) ?_
    · exact (mem_all_valuation_iff_integral (algebraMap _ G)).1 (IntermediateField.isAlgebraic_adjoin_iff.2 (hb ⟨x, Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ j, Finset.mem_biUnion.2 ⟨k, hk, hx⟩⟩⟩)).isIntegral O fun b =>
          hO ⟨b.1, baseKernel_le (fun i => var_mem_adjoin _ (Sum.inr i)) b.2⟩
    · rintro _ ⟨i, rfl⟩; exact hO ⟨_, var_mem_adjoin _ (Sum.inl i)⟩
  · rw [Polynomial.notMem_support_iff.1 hk, map_zero]; exact isIntegral_zero

theorem exists_polynomial_simple_root {K R : Type} [Field K] [CharZero K] [Algebra K G] [CommRing R] {j : R →+* G} (hF : IsSpanQuotient K j) {a : G}
    (h : IsIntegral K a) : ∃ P : Polynomial R, P.eval₂ j a = 0 ∧ (Polynomial.derivative P).eval₂ j a ≠ 0 := by
  classical
  choose x y hyPos e using fun k => hF.rescaleUnit ((minpoly K a).coeff k)
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := j) _).1 ((Polynomial.lifts_iff_coeff_lifts
    ((minpoly K a).map (algebraMap K G) * Polynomial.C (∏ k ∈ (minpoly K a).support, j (y k)))).2 fun k => by
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]
      by_cases hk : k ∈ (minpoly K a).support
      · rw [← Finset.mul_prod_erase _ _ hk, ← mul_assoc, e, ← map_prod, ← map_mul]; exact ⟨_, rfl⟩
      · rw [Polynomial.notMem_support_iff.1 hk, map_zero, zero_mul]; exact ⟨0, map_zero j⟩)
  refine ⟨P, by rw [← Polynomial.eval_map, hP, Polynomial.eval_mul, Polynomial.eval_map_algebraMap, minpoly.aeval,
    zero_mul], ?_⟩
  rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hP, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, Polynomial.eval_mul,
    Polynomial.derivative_map, Polynomial.eval_map_algebraMap, Polynomial.eval_C]
  exact mul_ne_zero ((minpoly.irreducible h).separable.aeval_derivative_ne_zero (minpoly.aeval K a))
    (Finset.prod_ne_zero_iff.2 fun k _ => hF.discriminant_ne_zero_of_adjoint (hyPos k))

theorem eqns [CharZero G] {σ ν : Type} [DecidableEq ν] (x : σ ⊕ ν → G) (hi : AlgebraicIndependent ℚ (x ∘ .inl))
    (h : ∀ j, IsIntegral (baseKernel (x ∘ .inl)) (x (.inr j))) : ∃ ρ : ν → MvPolynomial (σ ⊕ ν) ℤ, ∀ j, aeval x (ρ j) = 0 ∧
      aeval x (pderiv (.inr j) (ρ j)) ≠ 0 ∧ ∀ i, i ≠ j → pderiv (.inr i) (ρ j) = 0 := by
  classical
  choose P h1 h2 using fun j => exists_polynomial_simple_root (has_small_quotient_adjoin hi) (h j)
  let f : MvPolynomial σ ℤ →+* MvPolynomial (σ ⊕ ν) ℤ := (rename Sum.inl).toRingHom
  have d0 : ∀ i a, pderiv (.inr i) (f a) = 0 := fun i a => by
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p k hp => rw [map_mul, Derivation.leibniz, hp]; simp [f]
  have d1 : ∀ i j (Q : Polynomial (MvPolynomial σ ℤ)), pderiv (.inr i) (Q.eval₂ f (X (.inr j))) =
      (Polynomial.derivative Q).eval₂ f (X (.inr j)) * pderiv (.inr i) (X (.inr j)) := fun i j Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, add_mul]
    | monomial m a =>
      rw [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, Derivation.leibniz, d0,
        Derivation.leibniz_pow, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
  have ev : ∀ j (Q : Polynomial (MvPolynomial σ ℤ)), aeval x (Q.eval₂ f (X (.inr j))) =
      Q.eval₂ (intPolyEval (x ∘ .inl)) (x (.inr j)) := fun j Q => by
    refine (Polynomial.hom_eval₂ Q f (intPolyEval x) _).trans ?_
    congr 1
    · exact RingHom.ext fun a => aeval_rename _ _ _
    · simp
  exact ⟨fun j => (P j).eval₂ f (X (.inr j)), fun j => ⟨(ev j _).trans (h1 j), by
    rw [d1, pderiv_X_self, mul_one, ev]; exact h2 j, fun i hi => by
      rw [d1, pderiv_X_of_ne (fun e => hi (Sum.inr_injective e).symm), mul_zero]⟩⟩

theorem chain_of_normal {K ι : Type} [Field K] [Algebra K G] [Fintype ι] (D : Derivation K G G) (x : ι → G)
    (f : MvPolynomial ι ℤ) : D (aeval x f) = ∑ l, D (x l) * aeval x (pderiv l f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]
      simp [mul_comm]
    · exact Finset.sum_congr rfl fun l _ => by ring

end MixedShimura2.Special2.K
