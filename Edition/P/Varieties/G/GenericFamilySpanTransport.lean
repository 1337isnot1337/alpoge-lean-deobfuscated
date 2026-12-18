/- Reading edition
Transports degree-D spanning conditions under linear coordinate changes and recombination
of generators, parametrizes ideals by generic families, and combines these to obtain
finitely many projection polynomials.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.G.GaloisInvariantReductionCharts
import P.Hypersurfaces.S.SpecializationOfTransformedForms
import P.Hypersurfaces.V.ValuationCoefficientsAndHeightConversion
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.B Set
namespace IdealCorrection
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (Poly2 N K)} {G : Fin q → Poly2 N K}

theorem span_condition_move_mul (o : GeometricHypotheses) {g : GL (Fin N) K} (s : spansDegreePart D (move g I) G) (h : GL (Fin N) K) :
    spansDegreePart D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : Poly2 N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : Poly2 N K →ₐ[K] Poly2 N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem span_condition_linear_recombine (s : spansDegreePart D I G) (m : GL (Fin q) K) : spansDegreePart D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem exists_GL_of_dyadicInvertible {g : Matrix (Fin N) (Fin N) ℚ} (h : IsDyadicInvertible g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × degreeMonomials N D → K} (h : eval2 (genericFamily N D q) y = eval2 (genericFamily N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × degreeMonomials N D → K) i, (eval2 (genericFamily N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (SpecializationAndDescent.map_form_of_coefficients (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((ValuationCoefficientBounds.coeff_sum_monomial_subtype _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → Poly2 N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : GeometricHypotheses)
include o
theorem not_isGeneralTypeSystem_or_exists_projection_finset [Fintype ι] (fb : IntegralLogTensorExpansion) (hProj13 : FramedHeightBoundHolds) (lo : HeightBoundImpliesFiniteness) (bounds_pull : uniformProjectionInFamilies) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, Good ψ O y ↔ hasIntegralModel (N - (n + 1)) O (eval2 U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, IsSpecialization2 y y' → aeval y' u ≠ 0 → ¬ IsGeneralTypeSystem n D (eval2 U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      FiniteSpecializationValues y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (Poly2 (n + 1) K), ∀ y' : ι → K, IsSpecialization2 y y' →
          aeval y' (u * u₀) ≠ 0 → IsGeneralTypeSystem n D (eval2 U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, IsProjectionPolynomial (hom_isSaturated (gen (eval2 U y'))) z := by
  by_cases hGeneric7 : IsGeneralTypeSystem n D (eval2 U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.comparisonExport N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => hGeneric7 (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, hComp, hArithInv⟩ := hGeneric7
  obtain ⟨pt, -, -, up⟩ := o.areaExport N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, hj⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, hIndAux, hPiSpec, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 hComp hArithInv hj
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (hProj13 E _ s p m y ψ τ π top ind hIndAux fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ hasIntegralModel (N - (n + 1)) O (eval2 U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := bounds_pull N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j hComp hj).1 (hj.2.2.trans g2) hPiSpec
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem genericFiber_orbit_parametrization {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (hInjective37 : ∀ y y' : ι → K, eval2 U y = eval2 U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, eval2 U (substitutedCoordinate a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (eval2 U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : spansDegreePart D (move g I) (eval2 U y)) :
    (∀ γ ∈ dyadicInvertiblePairs N q, ∃ g, spansDegreePart D (move g I) (eval2 U (substitutedCoordinate a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, spansDegreePart D (move g I) (eval2 U y')) → ∃ γ, y' = substitutedCoordinate a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', hgEq⟩ => ?_⟩
  · obtain ⟨h, e⟩ := exists_GL_of_dyadicInvertible (K := K) hγ.1
    obtain ⟨m, e'⟩ := exists_GL_of_dyadicInvertible (K := K) hγ.2
    have := span_condition_linear_recombine (span_condition_move_mul o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := span_condition_move_mul o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (eval2 U y' j)).2 ((hgEq _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, hInjective37 _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end IdealCorrection

attribute [local irreducible] genericFamily degreeMonomials in
theorem finite_projection_polynomials_of_inputs : GeometricHypotheses → IntegralLogTensorExpansion → FramedHeightBoundHolds → HeightBoundImpliesFiniteness → FiniteCoveringPrinciple → genericFamilyParametrization → uniformGeneratorDegree → uniformProjectionInFamilies → finiteProjectionPolynomials := by
  intro o fb hProj13 lo of hUp lb bounds_pull N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := hUp N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (Poly2 (n + 1) K) (fun y => IsGeneralTypeSystem n D (eval2 (genericFamily N D q) y))
    (fun y χ => IsProjectionPolynomial (hom_isSaturated (gen (eval2 (genericFamily N D q) y))) χ) fun E _ _ y top => IdealCorrection.not_isGeneralTypeSystem_or_exists_projection_finset o fb hProj13 lo bounds_pull hom top ((ha E).2 y).1
  refine ⟨c, fun I hI => ?_⟩
  obtain ⟨l1, hLowerBound⟩ := lb K T I hI
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, htSpec, r⟩ := hc {y | ∃ g, spansDegreePart D (move g I) (eval2 (genericFamily N D q) y)}
    ⟨fun y h => h.elim fun g sd => IdealCorrection.genericFiber_orbit_parametrization o (fun _ _ => IdealCorrection.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := hLowerBound O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at htSpec
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, ValuationExtension7.isFunctionField_mulVec o.move htSpec, r⟩

end ProjectiveVarieties2.D
