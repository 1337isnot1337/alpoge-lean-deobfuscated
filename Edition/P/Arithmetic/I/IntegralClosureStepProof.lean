/- Reading edition
Proves the integral closure step by showing valuation subrings containing the constants
contain functions integral over the relevant ring.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

theorem integral_closure_step : IntegralClosureStep2 := by
  intro _ _ _ _ _ _ hR _ k F _ _ _ _ f g _
  have hsub : ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) → f ∈ V →
      Subring.ofClass (Algebra.adjoin k {f}) ≤ V.toSubring := by
    intro V hk hf
    have hle : Algebra.adjoin k {f} ≤
        { V.toSubring with algebraMap_mem' := hk } :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hf)
    exact fun x hx => hle hx
  constructor
  · intro hg P hf
    rw [← hR k F P g]
    have : IsIntegrallyClosedIn P.R.toSubring F := inferInstanceAs (IsIntegrallyClosedIn P.R F)
    have hle := (Subring.integralClosure_subring_le_iff (S := Algebra.adjoin k {f})
      (T := P.R.toSubring)).mpr (hsub P.R P.algebraMapMem ((hR k F P f).mpr hf))
    exact hle hg
  · intro h
    by_contra hg
    have : IsIntegrallyClosedIn (integralClosure (Algebra.adjoin k {f}) F).toSubring F :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin k {f}) F) F)
    obtain ⟨V, hV, hgV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure (Algebra.adjoin k {f}) F).toSubring) hg
    have hmem : ∀ a ∈ Algebra.adjoin k {f}, a ∈ V := fun a ha =>
      hV (show a ∈ integralClosure (Algebra.adjoin k {f}) F from
        isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {f})))
    let P : Place5 k F :=
      { R := V
        algebraMapMem := fun c => hmem _ (Subalgebra.algebraMap_mem _ c)
        ne_top := fun e => hgV (e ▸ ValuationSubring.mem_top g) }
    exact hgV ((hR k F P g).mpr (h P ((hR k F P f).mp
      (hmem f (Algebra.self_mem_adjoin_singleton k f)))))

end ArithmeticCore.ValuedFunctionFields
