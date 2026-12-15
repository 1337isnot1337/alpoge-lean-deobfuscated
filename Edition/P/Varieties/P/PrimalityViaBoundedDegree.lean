/- Reading edition
Proves that for locally complete intersection generators over an algebraically closed
field the saturated ideal is prime exactly when it is prime up to every degree, via a
Nullstellensatz description.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.E

theorem LocalCompleteIntersection.mem_saturation_iff_vanishes (o : CoreFoundations) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → Poly2 N k} (s : IsLocalCompleteIntersection c G) (f : Poly2 N k) :
    f ∈ hom_isSaturated (gen G) ↔ ∀ x, CoordinateFamily G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem prime_iff_prime_to_degree : CoreFoundations → PrimeIffPrimeToDegree := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [IsPrimeToDegree, ← LocalCompleteIntersection.mem_saturation_iff_vanishes o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((LocalCompleteIntersection.mem_saturation_iff_vanishes o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((LocalCompleteIntersection.mem_saturation_iff_vanishes o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end ProjectiveVarieties2.C
