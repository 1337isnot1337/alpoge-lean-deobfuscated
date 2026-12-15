/- Reading edition
Defines the logarithmic differential of a normalized chart section and collects ordinary
minors together with determinants obtained by replacing one row by that differential.
-/

module
public import P.Consequences.R.RationalTangentChartFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

namespace NormalizedFunctionField
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)

def chartLogDifferential2 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.derivationVector (t / Z.ξ b ^ e)

def rowReplacementMinor {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def chartMinors {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.selectedRowDet w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.rowReplacementMinor w (Z.chartLogDifferential2 t e b) p.1 p.2)

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
