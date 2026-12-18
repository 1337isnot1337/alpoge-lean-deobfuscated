/- Reading edition
Extends valuation subrings along field maps and finds valuative points on varieties with a
unit linear form, deducing controlled approximation from imported model hypotheses.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.V.ValuationOfPrimeChainsAndMaps
import P.Varieties.I.IdentityMinorFramesOverValuationRings

set_option autoImplicit false
namespace ProjectiveVarieties2.ControlledApproximation3
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem exists_section_valuation_eq_one {J : Ideal (Poly2 N O)} {e : ℕ} {γ : ChartPolynomialFamily N n a O} (hγ : DeterminantChartData n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : On2 J (φ.comp O.subtype) x) (hxMem17 : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, hxMem17 i⟩, rfl⟩
  have e1 : ∀ f : Poly2 N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have hResidueNe : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, hWitness⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => hResidueNe (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := ProjectiveVarieties2.basis9.exists_nonzero_minor_of_linearIndependent2 li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, hWitness]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ hResidueNe)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (hInjective39 : ∀ u, ρ u = 0 → u = 0)
    (hUnitReflect : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => hInjective39 u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have hyNe : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ hyNe)).trans (map_one φ)
    obtain ⟨v, hWitness⟩ := (hUnitReflect ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val hWitness
    rw [inv_mul_eq_one₀ hyNe] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem exists_extension_point_unit_valuation {J : Ideal (Poly2 N O)} (h : HasIrreducibleReduction J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ On2 J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, hLeJ, hPeriodic, hDefinable, hPSpec, hLinearCoeff, -⟩ := h l hl
  obtain ⟨L', _, O', π, hPiSpec, hPiMap⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : Poly2 N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, StageReduction.exists_valuationSubring_of_prime_le hPeriodic⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => hDefinable u ((hPiSpec _).1 z)) fun u z => by
    by_contra hn
    exact (hPiMap _).1 z (hPSpec (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : Poly2 N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have hSumMap : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [hSumMap]
    exact (O'.valuation_eq_one_iff _).1 ((hPiMap _).2 hLinearCoeff)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (hPiSpec f).2 (hLeJ hf)]
    rfl

theorem chartValuationBound_of_comap_isModel (o : DirectionsIncluded) (I : Ideal (Poly2 N L)) (h : importedIsModel n d a b (I.comap (map O.subtype))) : ChartValuationBound n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, hJCond, hJAux, rfl⟩ : ∃ J : Ideal (Poly2 N O), importedIsModel n d a b J ∧ HasIrreducibleReduction J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.pointData2 N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := hJCond.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx hxMem17 ⟨i, hi⟩ => ?_⟩, fun l hlS ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := exists_section_valuation_eq_one O hγ φ O' x hO ((on L' φ x).1.1 hx) hxMem17 i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := exists_extension_point_unit_valuation O hJAux (fun i => ⟨l i, hlS i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end ProjectiveVarieties2.ControlledApproximation3

namespace ProjectiveVarieties2
theorem good_model_controlled_approx : DirectionsIncluded → GoodModelControlledApprox := fun o _ _ _ _ _ _ _ _ O _ h => ControlledApproximation3.chartValuationBound_of_comap_isModel O o _ h.2
end ProjectiveVarieties2
