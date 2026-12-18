/- Reading edition
Shows images of algebraic constants stay algebraic and evaluate to themselves, and
combines lift existence with Galois conjugation to assemble the valuation point comparison
result.
-/

import P.PureShimura.L.LowRankUnderTranslation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.pointAtSix
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : SquareMatrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : Place2 p} {H : Transfer4.WeightedLieData s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.GaussianFiltrationData v M R)
theorem slotDegree (r : W.AdmissibleSubring v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.consistentBlockSum y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.GaussianFiltrationData v M R, δ.Condition δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.consistentBlockSum y (Ψ a) (x (δ.lam a))) → δ'.FieldInequalityAt x y := by
  have e : (δ.lam.comp (subringEquivMap δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((equivMap_symm_apply (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.consistentBlockSum y (Ψ a) (x (δ.lam a))) →
      W.CoordinateFamily y ((flattenMatrix v x).comp (δ.lam.comp (subringEquivMap δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← equivMap_symm_apply a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.wittAdditionPullback, _, δ.g, e.symm ▸ δ.inducedMap, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem isAlgebraic_int_image_of_algebraic (μ : S →+* R) {b : S} {c : AlgNumbers} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap AlgNumbers ℂ).toIntAlgHom
    (algebraMap AlgNumbers ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraic_algebraic_number c))).algHom (algebraMap AlgNumbers W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem hNotDvdSub {n : ℕ} {t : Fin n → R} (g : EtaleCoordsWithDomainQuotient p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.FieldOfDefinition H N)
include A
theorem evaluation_algebraic_constant {ε : S →+* ℂ} (h : W.CoordinateFamily y ε) {b : S} {c : AlgNumbers} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).model_hom_ext_of_projection (e ▸ A.eval_apply2 h.mem_hom_iff_intertwines c)
variable (P : W.GoodPrimeData N v) (hGeneric14 : SpecializationStatement2)
include P hGeneric14
theorem sig (torsion_bound_of_projection_inputs : UniversalLiftExists) (x : R →+* v.V) : ∃ σ, IsProductDecomp v.V σ ∧ ∀ (b : δ.S) (c : AlgNumbers), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := torsion_bound_of_projection_inputs p _ R _ P.pr.1 δ.inducedMap
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (hGeneric14 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.inducedMap (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (isAlgebraic_int_image_of_algebraic (ι.comp δ.lam) f)).trans (congrArg σ (evaluation_algebraic_constant A h f))⟩
variable (pt : MixedArithmeticStatement)
include pt
theorem up (η : R →+* Q) (g : EtaleCoordsWithDomainQuotient p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.FieldInequalityAt (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (hGeneric14 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.inducedMap x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((flattenMatrix v (x.comp η)).comp δ.lam) δ.hModLoc).1 fun b c' f =>
    (congrArg Subtype.val (c _ (isAlgebraic_int_image_of_algebraic δ.lam f))).trans (evaluation_algebraic_constant A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem valuation_point_comparison_holds (torsion_bound_of_projection_inputs : UniversalLiftExists) : chartDataProperties := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.hModLoc.exists_finite_valuation_conditions.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, lowRank_base A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.inducedMap, δ.iso,
    x₀, y₀, h₀.upper_companion δ.hModLoc.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P hGeneric14 pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P hGeneric14 torsion_bound_of_projection_inputs x
    obtain ⟨y', u, k, c⟩ := exists_galois_lift2 A (fixes_field_of_valuation_fixed A P h) h₀.mem_hom_iff_intertwines
    refine ⟨?_, fun y f => ⟨A.selectCoordinateBlock (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.hModLoc).1 fun b c' f => (e b c' f).trans (((δ.hModLoc.preserves_pairing_of_additivity σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.eval_apply2 h₀.mem_hom_iff_intertwines c')).model_hom_ext_of_projection (f ▸ A.eval_apply2 (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (fixes_field_of_valuation_fixed A P h) k
    have r := lowRank_map_automorphism A P δ.hModLoc h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := S_le_eqLocus A (fixes_field_of_valuation_fixed A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((flattenMatrix v x).comp (δ.lam.comp (subringEquivMap δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (mapAlgebraic σ.symm c') (Ψ.injective ((equivMap_symm_apply b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.consistentBlockSum y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.consistentBlockSum y₁ (Ψ a) (x (δ.lam ((subringEquivMap δ.S Ψ.toRingHom).symm (subringEquivMap δ.S _ a)))) := g (subringEquivMap δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.hModLoc.le a)
    have g2 := fun a => (A.hasValue_action_iff m f.mem_hom_iff_intertwines).2 (g' a)
    obtain ⟨δ', a, b⟩ := slotDegree δ (Ψ := Ψ.trans (W.π (queryKey γ.1)).toRingEquiv) (by
      have := lowRank_translate_congruence A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.congruence_fixes_baseChart m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (fixes_field_of_valuation_fixed A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.FieldInequalityAt x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.GaloisCompatibleData σ y y' w → sameValueAt M (w M) (u M) →
        ∀ a : δ.S, W.consistentBlockSum y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.hModLoc.exists_finite_valuation_conditions.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P hGeneric14 pt (.id R) δ.inducedMap 1 (hNotDvdSub δ.inducedMap)
    obtain ⟨y', w, k', c'⟩ := exists_galoisLink_congruent k L.1 L.2 e.mem_hom_iff_intertwines
    obtain ⟨δ', a, b⟩ := slotDegree δ (lowRank_map_automorphism A P δ.hModLoc h k t) (S_le_eqLocus A (fixes_field_of_valuation_fixed A P h) t) (c x ((σ.toRingHom.comp (flattenMatrix v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end PureShimura2.extendLie.pointAtSix
