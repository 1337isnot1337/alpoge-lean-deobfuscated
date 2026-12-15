/- Reading edition
Shows coefficient maps commute with assembling forms from coefficients, transfers integral
transformed coefficients through a subring specialization, and derives the transformed
coefficient size transfer from size and root bounds.
-/

import P.Varieties.C.CanonicalClassAnalyticStatements
import P.Hypersurfaces.S.SpecializationOfTransformedForms

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ProjectiveVarieties2
theorem CoeffPolynomial.map_form_of_coefficients {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s n d → A) : map f (ofCoeffs2 x) = ofCoeffs2 fun α => f (x α) := by
  simp only [ofCoeffs2, map_sum, map_monomial]
theorem CoeffPolynomial.transformed_coeffs_specialize (hDescent12 : ActionLaws) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : multiDegreeSupport s n d → K) (y : multiDegreeSupport s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (hInvMem41 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (CoordIndex s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (linearSubst4 g.val (map j (ofCoeffs2 x))).coeff α ∧ (linearSubst4 G.val (map f (ofCoeffs2 y))).coeff α = ψ (z α) ∧ (α ∉ multiDegreeSupport s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := SmoothHypersurfaces2.SpecializationAndDescent.size2 A g m1 hInvMem41
  choose m hm using h
  obtain ⟨v, hvEq⟩ : ∃ v : multiDegreeSupport s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (ofCoeffs2 v) = map j (ofCoeffs2 x) := by
    rw [CoeffPolynomial.map_form_of_coefficients A.subtype v, CoeffPolynomial.map_form_of_coefficients j x]
    exact congrArg ofCoeffs2 (funext fun α => congrArg Subtype.val (hvEq α))
  have a2 : map ψ (ofCoeffs2 v) = map f (ofCoeffs2 y) := by
    rw [CoeffPolynomial.map_form_of_coefficients ψ v, CoeffPolynomial.map_form_of_coefficients f y]
    exact congrArg ofCoeffs2 (funext fun α => (congrArg ψ (hvEq α)).trans (hm α))
  have e1 := ((hDescent12 s n A (ofCoeffs2 v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((hDescent12 s n A (ofCoeffs2 v)).2.2.2.2.2.1 _ ψ).1 G.val
  have hSupportSub : (linearSubst4 G.val (ofCoeffs2 v)).support ⊆ multiDegreeSupport s n d := ((hDescent12 s n A (ofCoeffs2 v)).2.2.2.1 d ((hDescent12 s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', hMapEq⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [hMapEq, a2] at e2
  generalize linearSubst4 G.val (ofCoeffs2 v) = P at e1 e2 hSupportSub
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (hSupportSub q)⟩
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2 in
theorem transformed_size_of_specialization : ActionLaws → SmoothHypersurfaces2.BoundedDegreeSpecializationLifts → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.SpecializedRootSizeBound → TransformedCoefficientSizeTransfer := by
  intro hDescent12 sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (multiDegreeSupport s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ multiDegreeSupport s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ multiDegreeSupport s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, hPsiSpec, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at hPsiSpec
  obtain ⟨G, z, hz⟩ := CoeffPolynomial.transformed_coeffs_specialize hDescent12 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ hPsiSpec.2.1 hPsiSpec.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ multiDegreeSupport s n d
  · have k := SmoothHypersurfaces2.SpecializationAndDescent.exists_specialized_polynomial_relation (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) hPsiSpec.1 hP (z α) (hQ α).1 (hPsiSpec.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact SmoothHypersurfaces2.SpecializationAndDescent.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (SmoothHypersurfaces2.SpecializationAndDescent.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact SmoothHypersurfaces2.SpecializationAndDescent.up SmoothHypersurfaces2.SpecializationAndDescent.size_one_zero (SmoothHypersurfaces2.SpecializationAndDescent.one2 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ multiDegreeSupport s n d, c α))))
end ProjectiveVarieties2
