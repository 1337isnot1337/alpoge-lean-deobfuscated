/- Reading edition
Constructs, for any number field and n ≥ 3, an abelian Galois extension whose infinite
places are all complex and which contains a primitive n-th root of unity.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_abelian_totally_complex_root_of_unity (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (_ : IsGalois K K'),
      (∀ a b : Gal(K'/K), a * b = b * a) ∧ (∀ w : InfinitePlace K', w.IsComplex) ∧
      ∃ ζ : K', IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec n K (CyclotomicField n K)
  refine ⟨CyclotomicField n K, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {n} K (CyclotomicField n K), ?_, ?_, ⟨_, hζ⟩⟩
  · intro a b
    apply hζ.autToPow_injective K
    rw [map_mul, map_mul, mul_comm]
  · have h0 : nrRealPlaces (CyclotomicField n K) = 0 := hζ.nrRealPlaces_eq_zero_of_two_lt (by omega)
    have hT : IsTotallyComplex (CyclotomicField n K) := nrRealPlaces_eq_zero_iff.mp h0
    exact hT.isComplex

end

end Deduction2.ZetaDivisibility
