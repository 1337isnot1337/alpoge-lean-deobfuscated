/- Reading edition
Shows that chart heights, local vectors and triple forms commute with base change along
ring maps, and uses this to derive the iterated map base change statement from the
direction inputs.
-/

import P.Varieties.D.DirectionsIncludedBundle

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2
namespace IteratedMapBaseChangeProof
variable {σ : ChartIndexData} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : PatchPolynomials σ A)

theorem eval_map_h (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.quarterMin j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem point2 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.quarterMin j).point2 φ β x i = P.point2 (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem liftValue (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.quarterMin j).liftValue φ β x w = P.liftValue (φ.comp j) β x w := by
  simp only [PatchPolynomials.liftValue, PatchPolynomials.quarterMin, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : DirectionsIncluded) {N : ℕ} {J : Type} [Fintype J] (G : J → Poly2 N A) (x : Fin N → K) :
    (On2 (gen (quarterMin j G)) φ x ↔ On2 (gen G) (φ.comp j) x) ∧
      (On2 (gen G) (φ.comp j) x → tangent2 (gen (quarterMin j G)) φ x = tangent2 (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end IteratedMapBaseChangeProof
open IteratedMapBaseChangeProof

theorem iterated_map_base_change_of_inputs : DirectionsIncluded → iteratedMapBaseChange := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → Poly2 σ.N' A), quarterMin (φ : A' →+* ℂ) (quarterMin j H) = quarterMin (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.quarterMin j).quarterMin (φ : A' →+* ℂ) = P.quarterMin (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [PatchPolynomials.quarterMin, map_map]
  have hQuarterMinDeriv : ∀ a, (fun i => coeffDerivation2 (δ' a) (quarterMin j G' i)) = quarterMin j fun i => coeffDerivation2 (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, quarterMin, quarterMin, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have hIterateEq : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), iteratedDerivativeVector ϑ δ' (quarterMin j G') (P.quarterMin j) φ v = iteratedDerivativeVector ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [iteratedDerivativeVector, derivationDirectional, e1, e2, hQuarterMinDeriv]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, hIterateEq,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [eval_map_h, point2, liftValue, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.periodPoints2 K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [liftValue]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [hIterateEq, hIterateEq, e1, e2]
    exact this

end ProjectiveVarieties2
