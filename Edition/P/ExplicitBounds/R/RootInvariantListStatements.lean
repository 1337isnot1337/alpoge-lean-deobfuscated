/- Reading edition
Defines companion matrices, normalized derivatives and recursive invariant lists of
polynomials, then states their properties, coefficient bounds near a root, and
factorization and logarithmic derivative bounds for power series roots.
-/

import P.ExplicitBounds.L.LevelBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companionMatrix (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def normalizedDerivative (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def hasseCharpoly (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companionMatrix n (normalizedDerivative n g)) (hasseDeriv k g)).charpoly

def local_arithmetic_main : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ local_arithmetic_main n (normalizedDerivative n g) ++
      (List.range (n + 1)).flatMap fun k => local_arithmetic_main n (hasseCharpoly n k g)

def genericMonic {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def rootInvariants {d : ℕ} (t : Fin d → R) : List R :=
  local_arithmetic_main d (genericMonic t) ++ local_arithmetic_main d ((-1) ^ d * (genericMonic t).comp (1 - X))
end Symbols

def rootInvariantsSpec : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), rootInvariants (φ ∘ t) = (rootInvariants t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Construction6.Small2 2 (factorialSixthPowerBound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def coeffBoundByDerivAtRoot : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def logDerivAtZero {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def companionCharpolyEval : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (companionMatrix n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def invariantsFactorization : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ local_arithmetic_main n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def rootLogDerivBound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ local_arithmetic_main n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivAtZero s) ≤ 1) →
    w (logDerivAtZero x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ local_arithmetic_main n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (logDerivAtZero s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (logDerivAtZero x - ρ * e) < 1

def rootLogDerivIntegral : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ local_arithmetic_main n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivAtZero s) ≤ 1) → w (logDerivAtZero x) ≤ 1

def factorizationFromInvariants : Prop := powerSeriesHensel → companionCharpolyEval → invariantsFactorization
def rootLogDerivBounds : Prop := companionCharpolyEval → invariantsFactorization → coeffBoundByDerivAtRoot → rootLogDerivBound ∧
    rootLogDerivIntegral

end ArithBounds.ProjectiveEstimates.LevelBounds
