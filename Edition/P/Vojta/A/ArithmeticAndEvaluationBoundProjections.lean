/- Reading edition
Extracts arithmetic, quotient evaluation and determinant estimates from a collection of
size bounds and specializes arithmetic estimates to inverses and integer casts.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2
variable {G : ℕ → ℕ}

namespace BoxEstimates
variable (h : BoxEstimates G)
include h

theorem arithmetic : Size2.ArithmeticSizeBounds G := h.1

theorem independence : Size2.IndependentSectionsOfPeriodBounds G := h.2.1

theorem dependent : Size2.HasTranscendenceBound G := h.2.2.1

theorem derivation_size_bound : Size2.DerivationSizeBound G := h.2.2.2.2.2.2.2.1

theorem norm : Size2.SpecialisationVanishingBound G := h.2.2.2.2.2.2.2.2.1

theorem simple_root_condition : Size2.Unramified2 G := h.2.2.2.2.2.2.2.2.2.1

theorem integral2 : Size2.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end BoxEstimates

namespace ArithmeticSizeBounds
variable (h : Size2.ArithmeticSizeBounds G) {E : IndependentParameterField} {g : ℕ} {a : E.K}
include h

theorem inv2 (ha : AlgOfSize2 g E.y a) : AlgOfSize2 (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem intCast2 (ha : AlgOfSize2 g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize2 (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end ArithmeticSizeBounds

end ArithmeticCore.V.Vojta.Size2
