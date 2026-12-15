/- Reading edition
Defines regularity by polynomial fractions and constructs cotangent evaluations,
determinants and their ratios using formal partial derivatives of multivariate power
series.
-/

module
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace NormalizedFunctionField

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r) {Index3 : Type}
  {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

def ratio_const_of_sq_eq (ω : CotangentGenerators ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I / Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀

end NormalizedFunctionField

def IsRegularFraction {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}
  (ω : CotangentGenerators ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (indexedWittVariables : Fin (r + 1) → ι)

def formalCotangentEntry (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (indexedWittVariables l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (indexedWittVariables l))

def formalCotangentMinor {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => formalCotangentEntry ω o w indexedWittVariables (I i) (ν j)).det

def formalMinorRatio {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  formalCotangentMinor ω o w indexedWittVariables ν I * (formalCotangentMinor ω o w indexedWittVariables ν I₀)⁻¹

end Series

end ArithmeticResults.GeneratedCotangent2
