/- Reading edition
Identifies cone membership and tangent spaces under complex specialization, packages
iterated derivatives as multilinear maps, and relates them to analytic flows along
holomorphic families.
-/

import P.Varieties.A.AnalyticBoundsAndLogarithmicTensors
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties2.IteratedDerivativeFrames
variable {k A J J' : Type} [Field k] [CommRing A] {σ : ChartIndexData} {p q N : ℕ}

theorem on_gen_iff_mem_cone (G : J → Poly2 N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : On2 (gen G) φ x ↔ x ∈ vanishingLocus2 (quarterMin φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem mem_tangent_iff_jacobian {G : J → Poly2 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : On2 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent2 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem mem_tangent_map_iff {G : J → Poly2 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : On2 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent2 (gen (quarterMin φ G)) (RingHom.id ℂ) x ↔ w ∈ tangent2 (gen G) φ x := by
  have h1 := (on_gen_iff_mem_cone G φ x).1 h
  rw [mem_tangent_iff_jacobian h, mem_tangent_iff_jacobian ((on_gen_iff_mem_cone (quarterMin φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [quarterMin, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [quarterMin, pderiv_map, eval₂_map, RingHom.id_comp]

theorem pointToModel_map (P : PatchPolynomials σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.quarterMin φ).point2 (RingHom.id ℂ) β x i = P.point2 φ β x i := by
  ext j
  simp only [PatchPolynomials.point2, PatchPolynomials.quarterMin, eval₂_map, RingHom.id_comp]

theorem chartValue_map (P : PatchPolynomials σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.quarterMin φ).liftValue (RingHom.id ℂ) β x w = P.liftValue φ β x w := by
  simp only [PatchPolynomials.liftValue, PatchPolynomials.quarterMin, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : MultiplicationOperatorModel σ.N' J'} {ϑ : IteratedDerivativeFamily σ J'}
  {ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ} {G : J → Poly2 σ.N A} {G' : J' → Poly2 σ.N' A} {P : PatchPolynomials σ A}

def iteratedDerivativeMap (ϑ : IteratedDerivativeFamily σ J') (δ : Fin p → Derivation k A A) (G' : J' → Poly2 σ.N' A) (P : PatchPolynomials σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) EllTwo := (ϑ (quarterMin (φ : A →+* ℂ) G') (P.quarterMin (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => quarterMin (φ : A →+* ℂ) fun j => coeffDerivation2 (δ a) (G' j)

omit [Fintype J'] in
theorem derivative_multilinear_apply (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    iteratedDerivativeMap ϑ δ G' P φ j v = iteratedDerivativeVector ϑ δ G' P φ v := rfl

theorem iterate_eq_on_analytic_family (co : HolomorphicSpecialization) (S : IteratedMapData k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (hAnalytic2 : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    HolomorphicPatchFamily U (fun w => quarterMin (Φ w : A →+* ℂ) G) (fun w => quarterMin (Φ w : A →+* ℂ) G') (fun w => P.quarterMin (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        iteratedFamilyDerivative ϑ (fun w => quarterMin (Φ w : A →+* ℂ) G') (fun w => P.quarterMin (Φ w : A →+* ℂ)) w v = iteratedDerivativeVector ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o hAnalytic2).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (quarterMin (Φ w : A →+* ℂ) G') (P.quarterMin (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o hAnalytic2).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem iteratedDerivative_ne_zero (co : HolomorphicSpecialization) (S : IteratedMapData k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    iteratedDerivativeVector ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := iterate_eq_on_analytic_family (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((chartValue_map P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((on_gen_iff_mem_cone G' _ x).1 h1) β w fun a => (mem_tangent_map_iff h1 _).2 (h2 a)))

end ProjectiveVarieties2.IteratedDerivativeFrames
