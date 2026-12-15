/- Reading edition
Identifies pole-bounded spaces with divisor spaces, compares genus formulas, and
constructs genus-preserving algebraic base changes of smooth curves and their split pairs.
-/

import P.Arithmetic.V.ValuationExtensionsAndPushoutDescent

noncomputable section
namespace ArithmeticCore.Pipeline.Descent3
open IntermediateField SmoothCurveData MilnorWood2 coordinateData.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [hasGraphSizeBound k M]

theorem is_integral_adjoin_iff_bounded_at_places (h : Pipeline.IntegralClosureProperties) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : Place2 k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, integral_closure_top_eq_closure]
  exact Iff.rfl

theorem pole_eq_red (h : Pipeline.IntegralClosureProperties) {t : M} (ht : Transcendental k t) (m : ℕ) :
    polePowerSpace k t m = combinedStageValue (m • (principalDivisorOfFunction k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, is_integral_adjoin_iff_bounded_at_places h ht, is_integral_adjoin_iff_bounded_at_places h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    mem_riemann_roch_iff_valuation_le, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, pole_divisor_spec t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem genus_eq_of_has_riemann_roch_genus (h : Pipeline.IntegralClosureProperties) {g : ℕ} (hg : HasRiemannRochGenus k M g) : coordinateData.V.genus2 k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (principalDivisorOfFunction k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, degree_pole_divisor_eq_finrank ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (principalDivisorOfFunction k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [pole_eq_red h ht] at h1
  rw [hd, divisorSpaceDimension] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem exists_refinement5 [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : SmoothCurveData E) :
    ∃ (C' : SmoothCurveData E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.RationalPoint2 → C'.RationalPoint2), IsBaseChange2 p ∧
      C'.genus2 = C.genus2 ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.centre2} = {(e x).centre2}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = localRing2 (e x).centre2 ↔ ∀ f, i f ∈ O ↔ f ∈ localRing2 x.centre2) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := curve_base_change_properties E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := weighted_copy_family_properties.baseChange7 E E' C C' p hp
  obtain ⟨-, u, hu⟩ := weighted_copy_family_properties.hKernelInput E C
  obtain ⟨-, v, hvSpec⟩ := weighted_copy_family_properties.hKernelInput E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).centre2 = x.centre2 := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = localRing2 y := by rw [← (hvSpec y).1, hy]
    have b : p y = x.centre2 := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).centre2 from (he x).le b]

def baseChangeSplit [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.Split2 E m) {C' : SmoothCurveData E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.RationalPoint2 → C'.RationalPoint2) (hp : IsBaseChange2 p)
    (he : ∀ x, p ⁻¹' {x.centre2} = {(e x).centre2}) : P.Split2 E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).centre2 = τ.x.centre2 from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((weighted_copy_family_properties.injectivity E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).centre2 = x.centre2 := fun x => (he x).ge rfl
    change (τ.y j).centre2 = (τ.y j').centre2
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.centre2) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem exists_refinement4 {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurveData k) [hasGraphSizeBound k C.field] : ∃ y : C.RationalPoint2 →
    Place2 k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = localRing2 x.centre2 := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := curveFieldComparison k C
  have : ∀ x, ∃ P : Place2 k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => exists_place_of_valuation_subring _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (valuation_lt_one_iff_zero_or_inv _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end ArithmeticCore.Pipeline.Descent3
