/- Reading edition
Defines a local pair score and twisted good reduction under linear changes of variables,
then states uniform height bounds for roots and for integer points on superelliptic
equations yᵐ = G(x,z).
-/

import P.GeometricBounds.R.RootDifferenceHeightStatements

noncomputable section

open NumberField Height Module Polynomial

namespace ArithmeticCore.MilnorWood2

section
variable {F : Type} [Field F] [NumberField F]

def dual_number_point_separation {d : ℕ} (α : Fin d → F) (w : FinitePlace F) : ℝ := (⨆ p : Fin d × Fin d, w (α p.1 - α p.2)) /
  ⨅ i, ⨆ p : {j // j ≠ i} × {j // j ≠ i}, w (α p.1.1 - α p.2.1)

def localPairScore {d : ℕ} (α : Fin d → F) : ℝ := ∑ᶠ w : FinitePlace F, Real.log (dual_number_point_separation α w)

def HasTwistedGoodReduction (m : ℕ) (f : F[X]) (w : FinitePlace F) : Prop := ∃ (a b c e s : F) (g : F[X]), a * e - b * c ≠ 0 ∧
  g = C (s ^ m) * MvPolynomial.aeval ![C a * X + C b, C c * X + C e] (f.homogenize f.natDegree) ∧
    g.natDegree = f.natDegree ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

end

def SuperellipticRootHeightBound : Prop := ∀ (d m r : ℕ), m ∣ d → d < m * (d - 2) → ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (diffHeight2 α - localPairScore α / m) / finrank F E ≤
        (1 + ε) * (primeSum2 {w | ¬ HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def SuperellipticPointBound2 : Prop := ∀ d m : ℕ, 3 ≤ d → 0 < m → ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

end ArithmeticCore.MilnorWood2
