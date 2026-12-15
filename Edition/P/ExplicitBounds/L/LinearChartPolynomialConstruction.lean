/- Reading edition
Homogenizes finite polynomial families and eliminates a root of a monic linear polynomial
to construct chart denominators, cofactors, and numerators.
-/

import P.ExplicitBounds.P.PeriodTransferConditions

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open MvPolynomial

theorem chart_eval_X {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    evalParamsAndVars c x (X v) = Sum.elim c x v := by
  simp [evalParamsAndVars]

private theorem chart_eval_C {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    evalParamsAndVars c x (C a) = a := by
  simp [evalParamsAndVars]

private theorem exists_bihomogenization_of_large_degree {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AuxiliaryVariable ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          evalParamsAndVars c' x Q = (c' none * x (.inl none)) ^ K * evalParamsAndVars c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, chart_eval_X, chart_eval_C, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨pThreshold, hPThreshold⟩ := hp
    obtain ⟨qThreshold, hQThreshold⟩ := hq
    refine ⟨max pThreshold qThreshold, fun K hK => ?_⟩
    obtain ⟨qForP, hQp⟩ := hPThreshold K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := hQThreshold K ((le_max_right _ _).trans hK)
    refine ⟨qForP + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, chart_eval_X, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, chart_eval_X, Sum.elim_inl, Sum.elim_inr, hx]
      ring

private theorem exists_family_chart_homogenization {γ ι φ κ : Type} [Finite κ]
    (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AuxiliaryVariable ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, evalParamsAndVars c' x (Q k) = (c' none * x (.inl none)) ^ K * evalParamsAndVars c t (P
              k) := by
  have := Fintype.ofFinite κ
  choose K₀ hK₀ using fun k => exists_bihomogenization_of_large_degree (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem eval_at_root_of_linear_eq_substitute {γ ι ζ φ : Type} (𝒜 : MonicEquationData γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R)
    (h : evalAtRoot c t Θ 𝒜.W = 0) (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot c t Θ q = evalParamsAndVars c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = evalParamsAndVars c t (-𝒜.W.coeff 0) := by
    rw [evalAtRoot, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalAtRoot, Polynomial.eval₂_at_apply]

theorem unit_equations_iff_of_cross_mul {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d)
    (hu : IsUnit u) (hn : u * n = d * b) : d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem unit_equation_iff_scaled_sum {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s)) (hn : u * s * n = d * (m * s - u * v)) :
    d * a = n ↔ m * s = u * (v + a * s) := by
  rw [unit_equations_iff_of_cross_mul hd hus hn]
  constructor <;> intro h <;> linear_combination -h

theorem exists_linear_chart_polynomials {γ ι ζ φ : Type} [Fintype ζ] [Fintype φ] (𝒜 : MonicEquationData γ ι ζ φ) (A e
    : ℕ)
    (hW : 𝒜.W.natDegree = 1) : ∃ den cof num, AuxiliaryPresentationCondition 𝒜 A e den cof num := by
  classical
  set θ := -𝒜.W.coeff 0
  obtain ⟨K₁, h₁⟩ := exists_bihomogenization_of_large_degree (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := exists_bihomogenization_of_large_degree (φ := φ) (∏ f, (𝒜.β f).eval θ)
  obtain ⟨K₃, h₃⟩ := exists_family_chart_homogenization (φ := φ) fun f => (𝒜.β f).eval θ
  obtain ⟨pairThreshold, h₄⟩ := exists_family_chart_homogenization (φ := φ) fun indexPair : φ × ζ =>
    (𝒜.z indexPair.1 indexPair.2).eval θ
  obtain ⟨productThreshold, h₅⟩ := exists_family_chart_homogenization (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval θ
  set K := K₁ + K₂ + K₃ + pairThreshold + productThreshold
  obtain ⟨dPoly, hD⟩ := h₁ K (by omega)
  obtain ⟨pPoly, hP⟩ := h₂ K (by omega)
  obtain ⟨bPoly, hB⟩ := h₃ K (by omega)
  obtain ⟨pairPoly, hPairPoly⟩ := h₄ K (by omega)
  obtain ⟨ePoly, hE⟩ := h₅ K (by omega)
  set N : MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ := X (.inl none) * X (.inr (.inl none))
  set n : MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ :=
    ∏ f, X (.inr (AuxiliaryVariable.sideVariable f true)) * X (.inr (AuxiliaryVariable.sideVariable f false))
  set S : Fin 4 → Bool → MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ := fun j s =>
    ∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (AuxiliaryVariable.sideVariable f s)) ^ A * ePoly f
  set U : Fin 2 → MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ := fun j => X (.inr (.inr (.inr j)))
  set y : MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ := X (.inr (.inl none)) ^ A
  refine ⟨N ^ (K + 1) * (y * dPoly * (∏ f, bPoly f) * n * U 0 * U 1 * S 2 true),
    N * pPoly * dPoly * (∏ f, bPoly f) * n * U 0 * N ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      (N ^ (K + 1) * (y * dPoly * (∏ f, bPoly f) * n * U 1) * (U 1 * S 2 true - U 0 * S 3 false))
      fun index => N ^ (K + 1) * (y * (∏ f, bPoly f) * n * U 0 * U 1 * S 2 true) *
        (X (.inr (AuxiliaryVariable.sideVariable index.1 index.2.1)) * pairPoly (index.1, index.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [N, map_mul, map_pow, chart_eval_X, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have hThetaAux := eval_at_root_of_linear_eq_substitute 𝒜 hW c t Θ hΘ
    have hS : ∀ j s, evalParamsAndVars c' x (S j s) = (c' none * x (.inl none)) ^ K *
        clearedWeightedSum A x (evalParamsAndVars c t 𝒜.D)
            (fun f => evalParamsAndVars c t ((𝒜.β f).eval θ)) j s := by
      intro j s
      simp only [S, map_sum, map_mul, map_pow, chart_eval_X, Sum.elim_inr, hE R c' x c t hc hx,
        map_prod, clearedWeightedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [hThetaAux, N, n, U, y, map_mul, map_pow, map_prod, chart_eval_X, Sum.elim_inl,
      Sum.elim_inr, hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hS]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
        h2.pow A, true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, chart_eval_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, hPairPoly R c' x c t hc hx, hS] at h'
          exact (unit_equations_iff_of_cross_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, chart_eval_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS] at h'
          exact (unit_equation_iff_scaled_sum hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, chart_eval_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS]
          exact (unit_equation_iff_scaled_sum hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, chart_eval_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, hPairPoly R c' x c t hc hx, hS]
          exact (unit_equations_iff_of_cross_mul hu hD' (by ring)).mpr (hs f s i)

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
