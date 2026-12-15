/- Reading edition
Shows ideal generation, zero loci, tangent spaces, model points, triple forms and log
charts are compatible with base change, and proves a holomorphic family statement.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AnalyticFamilyBlockLifts

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 Topology

namespace ProjectiveVarieties2
namespace BaseChange6
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem gen_baseChange_eq_map (G : J → Poly2 N A) : gen (quarterMin φ G) = (gen G).map (map φ : Poly2 N A →+* Poly2 N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem on_gen_baseChange_iff (G : J → Poly2 N A) (x : Fin N → K) : On2 (gen (quarterMin φ G)) ψ x ↔ On2 (gen G) (ψ.comp φ) x := by
  rw [gen_baseChange_eq_map]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : Poly2 N A →+* Poly2 N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem mem_tangent_of_map (G : J → Poly2 N A) (x w : Fin N → K) (h : w ∈ tangent2 (gen (quarterMin φ G)) ψ x) : w ∈ tangent2 (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((gen_baseChange_eq_map φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : ChartIndexData} (P : PatchPolynomials σ A)

theorem point_to_model_map2 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.quarterMin φ).point2 ψ β x i = P.point2 (ψ.comp φ) β x i :=
  funext fun j => by simp only [PatchPolynomials.point2, PatchPolynomials.quarterMin, eval₂_map]

theorem triple_form_map (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.quarterMin φ).liftValue ψ β x w = P.liftValue (ψ.comp φ) β x w := by
  simp only [PatchPolynomials.liftValue, PatchPolynomials.quarterMin, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem is_log_chart_map {G : J → Poly2 σ.N A} {G' : J' → Poly2 σ.N' A} (h : IsCompatiblePatch G G' P) : IsCompatiblePatch (quarterMin φ G) (quarterMin φ G') (P.quarterMin φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.quarterMin φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.periodPoints2 K (ψ.comp φ) x ((on_gen_baseChange_iff φ ψ G' x).1 o)
  simp only [e, point_to_model_map2, triple_form_map, on_gen_baseChange_iff]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => mem_tangent_of_map φ ψ G' x _ (t c)⟩⟩⟩

theorem isSmoothCanonical_zero_zero {n d a b : ℕ} {G : J → Poly2 N A} (h : IsSmoothCanonical n d a b G) : IsSmoothCanonical n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem coeff_derivation_apply {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : Poly2 N A) (α : Fin N →₀ ℕ) : (coeffDerivation2 D F).coeff α = D (F.coeff α) := by
  simp only [coeffDerivation2, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end BaseChange6

theorem holomorphic_family_proof : DirectionsIncluded → HolomorphicSpecialization := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : Poly2 N A), IsHolomorphicFamily U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨BaseChange6.isSmoothCanonical_zero_zero hG, AlgebraicStages2.primeBlockLift_of_analytic_family o.toFormLaws G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v hv => ?_⟩,
    fun σ G G' P h h' hP => ⟨AlgebraicStages2.primeBlockLift_of_analytic_family o.toFormLaws G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, AlgebraicStages2.primeBlockLift_of_analytic_family o.toFormLaws G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => BaseChange6.is_log_chart_map _ P hP⟩⟩
  funext j
  ext α
  simp only [isVector_sum_elim, derivationDirectional, quarterMin, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    BaseChange6.coeff_derivation_apply, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact hv _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun hMem => hα ?_
      rw [degreeMonomials, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans hMem, Finset.subset_univ _⟩
    simp [h0]

end ProjectiveVarieties2
