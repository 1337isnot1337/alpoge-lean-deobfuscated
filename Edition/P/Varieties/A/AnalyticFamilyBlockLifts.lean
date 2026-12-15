/- Reading edition
Proves continuity of polynomial evaluation along analytically varying ring maps and that
an analytic family of good homogeneous systems admits prime block lifts on an open set.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 Topology

namespace ProjectiveVarieties2
namespace AlgebraicStages2

theorem continuousAt_eval_prod {N p : ℕ} {A : Type} [CommRing A] (Φ : (Fin p → ℂ) → A →+* ℂ) (y : Fin p → ℂ) (x : Fin N → ℂ)
    (h : ∀ a, ContinuousAt (fun y' => Φ y' a) y) (f : Poly2 N A) :
    ContinuousAt (fun q : (Fin p → ℂ) × (Fin N → ℂ) => eval₂ (Φ q.1) q.2 f) (y, x) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    exact ContinuousAt.comp (f := Prod.fst) (x := (y, x)) (h a) continuousAt_fst
  | add f g hf hg =>
    simp only [eval₂_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [eval₂_mul, eval₂_X]
    exact hf.mul ((continuous_apply i).comp continuous_snd).continuousAt

theorem primeBlockLift_of_analytic_family (k : FormLaws) {N n d a b p : ℕ} {A J : Type} [CommRing A] [Fintype J] (G : J → Poly2 N A)
    (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →+* ℂ) (hG : IsSmoothCanonical n d a b G) (hU : IsOpen U)
    (hΦ : ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) : HolomorphicSmoothFamily n d a b U fun y => quarterMin (Φ y) G := by
  have holo : ∀ f : Poly2 N A, IsHolomorphicFamily U fun y => map (Φ y) f := by
    intro f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨hU, fun j => holo (G j), fun y _ j => (hG.1 j).map _, ?_, ?_⟩
  · intro y hy x hx
    have hon : On2 (gen G) (Φ y) x := by
      rw [((k.gen N A J G).1 ℂ (Φ y) x).1]
      refine ⟨hx.1, fun j => ?_⟩
      have := hx.2 j
      rwa [quarterMin, eval_map] at this
    obtain ⟨ι, κ, h, hh, hSpec⟩ := hG.2.1 ℂ (Φ y) x hon
    rw [eval₂_mul] at hSpec
    refine ⟨ι, κ, ?_, ?_⟩
    · rw [((k.gen N A J G).2.2.2 ℂ (Φ y)).2.1, eval_map]
      exact right_ne_zero_of_mul hSpec
    · have hc := continuousAt_eval_prod Φ y x (fun a => (hΦ a y hy).continuousAt) h
      filter_upwards [hc.eventually_ne (left_ne_zero_of_mul hSpec)] with q hq hz j
      simp only [quarterMin, eval_map] at hz ⊢
      have hle : gen (G ∘ ι) ≤ RingHom.ker (eval₂Hom (Φ q.1) q.2) := by
        rw [gen, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hz i
      have h0 : eval₂ (Φ q.1) q.2 (h * G j) = 0 := hle (hh j)
      rw [eval₂_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left hq
  · obtain ⟨e, γ, hγ⟩ := hG.2.2
    refine ⟨e, fun y l S => map (Φ y) (γ l S), fun l S => holo _, fun y _ => ?_⟩
    have := ((k.sat N A (gen G)).2.2.2.2.2.2 ℂ (Φ y)).2.2.1 n a b e γ hγ
    rw [← ((k.gen N A J G).2.2.2 ℂ (Φ y)).1] at this
    exact this

end AlgebraicStages2

theorem analytic_family_block_lift_proof : FormLaws → DerivativeOfSpecialization := by
  intro hGramBounds s N n d a b p k A _ _ _ _ F U Φ hF hU hΦ
  refine ⟨AlgebraicStages2.primeBlockLift_of_analytic_family hGramBounds (components3 d F) U (fun y => (Φ y : A →+* ℂ)) hF hU hΦ, fun q δ c y v hv => ?_⟩
  obtain ⟨e, -, he⟩ := (hGramBounds.components3 s N d).1
  funext j
  ext α
  have hd : ∀ i, (components3 d (derivCoeffs2 (δ i) F) j).coeff α = δ i ((components3 d F j).coeff α) := fun i => by
    rw [he, he, ((hGramBounds.linearSubst4 s N A F).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  simp only [isVector_sum_elim, quarterMin, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    hd, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact hv _
  · have h0 : (components3 d F j).coeff α = 0 := by
      refine (hF.1 j).coeff_eq_zero fun hMemSupport => hα ?_
      rw [degreeMonomials, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans hMemSupport, Finset.subset_univ _⟩
    simp [h0]

end ProjectiveVarieties2
