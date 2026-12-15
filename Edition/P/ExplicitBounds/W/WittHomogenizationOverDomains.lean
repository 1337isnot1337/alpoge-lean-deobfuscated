/- Reading edition
Extends a Witt homogenization evaluation identity from fields to integral domains and
derives the bounded homogenization statement from the construction hypotheses.
-/

import P.ExplicitBounds.W.WittPerturbationPrinciples

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem homogenization_eval_of_domain {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : Construction6.TruncWittPoly K n ζ} {R' : Construction6.TruncWittPoly K n (Option ζ)}
    (homogeneousEvaluation : ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : CoordinateFamily p (Option ζ) A) (y : CoordinateFamily p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((CoordinateFamily.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [ev_map_eq, homogeneousEvaluation, hc, map_mul, map_pow, map_pow, ev_map_eq]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [CoordinateFamily.map, hx, map_mul]

theorem homogenizeWittPoly (jump_iterate_property : Construction6.wittToolkit) : WittHomogenization := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hRPrime, -, homogeneousEvaluation⟩ := (jump_iterate_property p K n).2.2.2.2 k R hn hR
  refine ⟨R', hRPrime, fun S _ _ x y => ?_⟩
  let u : CoordinateFamily p (Option ζ) (Construction6.TruncWittPoly K n (Option ζ)) := wittVariables p (fun _ => n) K
  let v : CoordinateFamily p ζ (Construction6.TruncWittPoly K n (Option ζ)) := fun w => u (some w)
  let u' : CoordinateFamily p (Option ζ) (Construction6.TruncWittPoly K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : CoordIndex fun _ : Option ζ => n) := by
    simp [u, wittVariables, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    homogenization_eval_of_domain homogeneousEvaluation u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : CoordinateFamily p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    truncate_map_ev_genericWitt (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [ev_map_eq]
    refine congrArg
        (fun f : Construction6.TruncWittPoly K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (CoordinateFamily.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : Construction6.TruncWittPoly K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_X z _
  rw [hx, key, map_mul, map_pow, map_pow, ev_map_eq, hy, hψ]

end ArithBounds.WittPerturbations
