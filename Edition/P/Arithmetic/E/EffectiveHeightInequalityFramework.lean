/- Reading edition
Defines auxiliary data for a variety with canonical, normal crossing, and ample divisors,
an exceptional closed set, height inequality predicates with error terms, and effective
and uniform forms of the inequality.
-/

import P.Arithmetic.W.WeilFunctionHeightBoundTransfer

noncomputable section
namespace ArithmeticCore.VarietyHeights
open NumberField Module TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.Complete2 Variety2

section
variable {k : Type} [Field k] [NumberField k] {V : Variety2 k}

structure Data2 (K D A : V.Divisor2) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas2 q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Size2 g
  form : K.IsDivisorOf2 (φ • wedge2 atlas.τ) ∧ AlgOfSize2 g atlas.τ φ
  equations : ∀ i, atlas.IsEquation2 g K i (κ i) ∧ atlas.IsEquation2 g D i (h i) ∧ atlas.IsEquation2 g A i (a i)
  sections : A.IsBigBy2 m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize2 g atlas.τ (σ l)

variable {K D A : V.Divisor2} {g : ℕ}

def Data2.exceptional2 (Δ : Data2 K D A g) (e : ℕ) : Set V.X :=
  K.support2 ∪ D.support2 ∪ A.support2 ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt2 x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded2 e H ∧ ¬ IsUnitAt2 x (MvPolynomial.aeval Δ.atlas.τ H)})

def Data2.IsModulus2 (Δ : Data2 K D A g) (e : ℕ) (ε : ℝ) (lK2 onePlusLogAbsDiscriminant lA2 : V.LocalHeight2) (N : ℕ+) : Prop :=
  HasModulus2 Δ.atlas K Δ.κ lK2 (factorialPNat e) N ∧ HasModulus2 Δ.atlas D Δ.h onePlusLogAbsDiscriminant (factorialPNat e) N ∧
    HasModulus2 Δ.atlas A Δ.a lA2 (factorialPNat e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Δ.exceptional2 e →
      -Real.log (N : ℕ) ≤ lA2.height2 P / finrank ℚ k)

def Inequality2 (lK2 onePlusLogAbsDiscriminant lA2 : V.LocalHeight2) (S : Finset (IndexSet k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.RationalPoint2 F) (err : ℝ) : Prop :=
  lK2.height2 P / finrank ℚ k + onePlusLogAbsDiscriminant.height2 P / finrank ℚ k ≤
    onePlusLogAbsDiscriminant.truncatedCount2 P S / finrank ℚ k + ε * (lA2.height2 P / finrank ℚ k) + err

def weilTerm2 (S : Finset (IndexSet k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm2)
end

def logDiscPerDegree (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def effectiveHeightStatement (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → (∃ g, Nonempty (Data2 K D A g)) ∧ ∀ (g : ℕ) (Δ : Data2 K D A g),
  (∀ e, IsClosed (Δ.exceptional2 e) ∧ Δ.exceptional2 e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ lK2 onePlusLogAbsDiscriminant lA2 : V.LocalHeight2,
    (K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 lA2 → ∃ N, Δ.IsModulus2 (G g) ε lK2 onePlusLogAbsDiscriminant lA2 N) ∧
  ∀ N, Δ.IsModulus2 (G g) ε lK2 onePlusLogAbsDiscriminant lA2 N →
    ∀ (S : Finset (IndexSet k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (B : ℕ),
      P.pt ∉ Δ.exceptional2 (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        Inequality2 lK2 onePlusLogAbsDiscriminant lA2 S ε P (logDiscPerDegree F + (B + weilTerm2 S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → Inequality2 lK2 onePlusLogAbsDiscriminant lA2 S ε P
        (2 ^ B * (B + weilTerm2 S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logDiscPerDegree F)))

def uniformHeightStatement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support2 ∪ D.support2 ∪ A.support2 ⊆ Z ∧
    ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant lA2 : V.LocalHeight2),
      K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 lA2 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
      Inequality2 lK2 onePlusLogAbsDiscriminant lA2 S ε P (logDiscPerDegree F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support2 ∪ D.support2 ∪ A.support2 ⊆ Z ∧
    ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant lA2 : V.LocalHeight2),
      K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 lA2 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
      Inequality2 lK2 onePlusLogAbsDiscriminant lA2 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logDiscPerDegree F))

end ArithmeticCore.VarietyHeights
