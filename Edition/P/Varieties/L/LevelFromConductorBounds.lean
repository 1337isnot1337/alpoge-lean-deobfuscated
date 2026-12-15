/- Reading edition
Proves that conductor bounds yield the recursive level step, using homogeneous component
shifts and integrality criteria via valuation subrings.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.T.TangentDimensionAndTranscendenceBases

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2.E

theorem Homogenize4.homogeneousComponent_mul_of_isHomogeneous5 {σ A : Type} [CommRing A] {u : MvPolynomial σ A} {e : ℕ} (hu : u.IsHomogeneous e) (r : ℕ) (g : MvPolynomial σ A) :
    homogeneousComponent (e + r) (u * g) = u * homogeneousComponent r g := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
  conv_rhs => rw [← sum_homogeneousComponent g, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homogeneousComponent_of_mem (hu.mul (homogeneousComponent_isHomogeneous i g)),
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i g)]
  simp

theorem Homogenize4.int {k L : Type} [Field k] [Field L] [Algebra k L] (A : Subalgebra k L) (σ : L)
    (h : ∀ O : ValuationSubring L, (∀ x ∈ A, x ∈ O) → σ ∈ O) : IsIntegral A σ := by
  have : σ ∈ (integralClosure (Subring.closure (A.toSubring : Set L)) L).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 V.2
  rw [Subring.closure_eq] at this
  exact this

theorem level_of_conductor : DirectionsIncluded → ArithmeticToolkit → JacobianConductorProperty → CanonicalFormExistence := fun o _ con N n d a b k J _ _ _ G hG hM e he => by
  obtain ⟨s1, s2, -, hS2Spec, -, hSatAux, -⟩ := o.sat N k (gen G)
  obtain ⟨P, hP, h1, h2⟩ := hM.integral k (RingHom.id k)
  have h3 : ∀ f, f ∈ P ↔ IsSaturated2 (gen G) f := fun f => by
    rw [h1, show (map (RingHom.id k) : Poly2 N k →+* Poly2 N k) = RingHom.id _ from RingHom.ext fun g => map_id g, Ideal.map_id]
    exact SetLike.ext_iff.1 s2 f
  obtain ⟨l₀⟩ : Nonempty (Fin N) := by
    by_contra h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 ((h3 1).2 fun l => (h ⟨l⟩).elim))
  obtain ⟨L, _, _, ξ, ht, hξ⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L),
      IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧ ∀ f, aeval ξ f = 0 ↔ f ∈ P := by
    let K := FractionRing (Poly2 N k ⧸ P)
    let π : Poly2 N k →ₐ[k] K := (IsScalarTower.toAlgHom k (Poly2 N k ⧸ P) K).comp (Ideal.Quotient.mkₐ k P)
    have h5 : π = aeval fun i => π (X i) := algHom_ext fun i => by rw [aeval_X]
    have hAdjoinMem : ∀ f, π f ∈ IntermediateField.adjoin k (Set.range fun i => π (X i)) := fun f =>
      IntermediateField.algebra_adjoin_le_adjoin k _ ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨f, (AlgHom.congr_fun h5 f).symm⟩)
    refine ⟨K, inferInstance, inferInstance, fun i => π (X i), eq_top_iff.2 fun u _ => ?_, fun f => ?_⟩
    · obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 N k ⧸ P) u
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact div_mem (hAdjoinMem p) (hAdjoinMem q)
    · rw [← h5]
      exact (map_eq_zero_iff _ (IsFractionRing.injective (Poly2 N k ⧸ P) K)).trans Ideal.Quotient.eq_zero_iff_mem
  have hl : ∀ l, ξ l ≠ 0 := fun l h => X_ne_zero l (h2 _ ((hξ _).1 (by rw [aeval_X, h])) (isHomogeneous_X _ l))
  have hS : ∀ f, aeval ξ f = 0 ↔ IsSaturated2 (gen G) f := fun f => (hξ f).trans (h3 f)
  obtain ⟨e₀, γ, hγ⟩ := hM.canonical
  replace hγ := (hSatAux n a b e₀ γ).1 hγ
  obtain ⟨w, c, -, -, -, hCSpec⟩ := hγ.2 L (algebraMap k L) ξ (fun h => hl l₀ (congrFun h l₀)) fun f m => (hS f).2 (s1 m)
  have key : ∀ l S, ∃ g : Poly2 N k, g.IsHomogeneous (e + a * (n + 1) + b) ∧
      ∀ l', X l' ^ e₀ * g - X l ^ e * γ l' S ∈ hom_isSaturated (gen G) := fun l S => by
    obtain ⟨σ, hσ⟩ : ∃ σ : L, ∀ l', aeval ξ (γ l' S) = ξ l' ^ e₀ * σ :=
      ⟨c * ∏ t, (Matrix.of fun i j => w i (S t j)).det, fun l' => (hCSpec l' S).trans (by ring)⟩
    have hi : IsIntegral (Algebra.adjoin k (Set.range ξ)) σ := Homogenize4.int _ _ fun O hO => by
      have : Nonempty (Fin N) := ⟨l₀⟩
      obtain ⟨l', hl'⟩ := Finite.exists_max fun i => O.valuation (ξ i)
      have h4 := TangentDimension.eval_smul_of_isHomogeneous24 (algebraMap k L) (ξ l')⁻¹ ξ (hγ.1 l' S)
      rw [← aeval_def ξ, hσ] at h4
      have h5 : σ = ξ l' ^ (a * (n + 1) + b) * eval₂ (algebraMap k L) ((ξ l')⁻¹ • ξ) (γ l' S) := by
        have := hl l'
        rw [h4, add_assoc, inv_pow, pow_add (ξ l') e₀]
        field_simp
      rw [h5]
      refine mul_mem (pow_mem (hO _ (Algebra.subset_adjoin ⟨l', rfl⟩)) _)
        (eval₂_mem (fun _ _ => hO _ (Subalgebra.algebraMap_mem _ _)) fun i => ?_)
      rw [← O.valuation_le_one_iff, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hl' i) zero_le'
    have hc : ∀ f ∈ gen (withJacobianMinors (N - (n + 1)) G), aeval ξ f * σ ∈ Algebra.adjoin k (Set.range ξ) := fun f m => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun u _ => ?_
      rw [map_mul, mul_assoc]
      refine mul_mem ((Algebra.adjoin_range_eq_range_aeval k ξ).ge ⟨_, rfl⟩) ?_
      rcases u with j | u
      · rw [show aeval ξ (withJacobianMinors (N - (n + 1)) G (.inl j)) = 0 from (hS (G j)).2 (s1 (Ideal.subset_span ⟨j, rfl⟩)), zero_mul]
        exact zero_mem _
      · exact con N n d a b k J G hG hM L ξ σ ht hS hi u.1 u.2
    obtain ⟨g, hg⟩ := (Algebra.adjoin_range_eq_range_aeval k ξ).le (hc _ (he l))
    replace hg : aeval ξ g = ξ l ^ e * σ := by simpa using hg
    refine ⟨_, homogeneousComponent_isHomogeneous _ g, fun l' => ?_⟩
    have h4 := ((o.gen N k J G).2.1 (fun _ => d) hG).2.1 (X l' ^ e₀ * g - X l ^ e * γ l' S) ((hS _).1 (by
      simp only [map_sub, map_mul, map_pow, aeval_X, hg, hσ]
      ring)) (e₀ + (e + a * (n + 1) + b))
    have h5 := (isHomogeneous_X_pow l e).mul (hγ.1 l' S)
    rw [show e + (e₀ + a * (n + 1) + b) = e₀ + (e + a * (n + 1) + b) by ring] at h5
    rwa [map_sub, Homogenize4.homogeneousComponent_mul_of_isHomogeneous5 (isHomogeneous_X_pow l' e₀), homogeneousComponent_eq_self h5] at h4
  choose g g1 g2 using key
  refine ⟨g, g1, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w', c', v1, v2, v3, hCPrimeSpec⟩ := hγ.2 K φ x x0 hx
  obtain ⟨l', hl'⟩ := Function.ne_iff.1 x0
  refine ⟨w', c', v1, v2, v3, fun l S => mul_left_cancel₀ (pow_ne_zero e₀ hl') ?_⟩
  have h4 := ((hS2Spec K φ x).1.2 ⟨x0, hx⟩).2 _ (g2 l S l')
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, hCPrimeSpec] at h4
  linear_combination h4

end ProjectiveVarieties2.E
