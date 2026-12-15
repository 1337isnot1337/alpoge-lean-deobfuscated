/- Reading edition
Defines pairs consisting of field generators, a derivation basis, and homogeneous boundary
equations, together with affine coordinate charts and logarithmic Jacobian determinants.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

section

namespace StatementData

open NumberField Height IsDedekindDomain Real Module MvPolynomial

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_eq_top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def chart2 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

noncomputable def logJacobian2 (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.shiftDerivation j (u i) / u i).det

end Pair

end StatementData
