/- Reading edition
Combines specialization to finitely generated coefficient fields with the case split on
approximation data to prove completeness of the bounded rational expression property.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.B.BaseFieldDescentLemmas
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
open Filter hiding map
namespace ProjectiveVarieties2.E
open PolynomialReduction2

theorem PolynomialReduction2.exists_scaled_effective_certificates (o : DirectionsIncluded) (wd : WordPolynomialBounds) (hCertificates2 : EventualCertificatesExist) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → Poly2 N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : IsNiceForm n d a b (determinantForm G)) : ∃ k, HasScaledEffectiveCertificates n a b k (quarterMin (algebraMap _ ℂ) G) y := by
  have denFun := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g denFun
  obtain ⟨-, -, hPowBound, hLatticeMem, -⟩ := o.determinantForm s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (components3 d (determinantForm G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (hLatticeMem α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (hPowBound β)))
  obtain ⟨⟨-, hScaleChain, hClosedSmul⟩, sp, -⟩ := g.nice
  rw [← ge] at hClosedSmul sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := hCertificates2 N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 hScaleChain, hClosedSmul⟩
  obtain ⟨P, P', pp, on⟩ := exists_invertible_rows_mem (S := {x | On2 (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S hFinite51 hS using fun t : AlgebraicClosure K => integral_eventually_finite_coeffs ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (hFinite51 _).union (hFinite51 _))
  obtain ⟨U, u0, hU⟩ := denFun _ fin
  obtain ⟨k, ⟨⟨hEventuallyK, hkGeE⟩, hWdK, hFiniteAll⟩, hRest⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : Vojta.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, hWdK, rfl⟩, ⟨e', hkGeE, _, hEventuallyK ℂ _ _ (Set.image_subset_iff.2 fun t m => hFiniteAll t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (hRest (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ hFiniteAll t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (hRest (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ hFiniteAll t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem PolynomialReduction2.exists_descent_to_closure_subfield {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → Poly2 N ℂ) (im : ∀ j, HasBoundedDegreeCoeffsIn (rangeWithZero y) d (G j)) :
    ∃ G₀ : J → Poly2 N (Subfield.closure (Set.range y)), quarterMin (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem PolynomialReduction2.interp (o : DirectionsIncluded) (wd : WordPolynomialBounds) (gi : EffectiveDataCriterion) (hCertificates2 : EventualCertificatesExist) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → Poly2 N ℂ)
    (ap : ∀ e, GoodHomogeneousSystem n d a b e G) (im : ∀ j, HasBoundedDegreeCoeffsIn (rangeWithZero y) d (G j)) : ∃ k, HasScaledEffectiveCertificates n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := exists_descent_to_closure_subfield y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.determinantForm s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact exists_scaled_effective_certificates o wd hCertificates2 y G₀ hG hn (((o.combineInputs s N n d a b _ (determinantForm G₀)).2 ℂ _).1 g)

theorem bounded_expression_complete : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → EventualCertificatesExist → HasEventualBound CertificateFromGeometricPoint := by
  intro o e gi hCertificates2 D
  unfold CertificateFromGeometricPoint
  rcases Classical.em (∀ e, GoodHomogeneousSystem D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, HasBoundedDegreeCoeffsIn (rangeWithZero D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := interp o e.interpolationInput gi hCertificates2 D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end ProjectiveVarieties2.E
