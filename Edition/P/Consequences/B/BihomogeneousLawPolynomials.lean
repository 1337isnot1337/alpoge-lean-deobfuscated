/- Reading edition
Defines the diagonal restriction of two-block polynomials, left and right weight
bihomogeneity, cross-term derivative polynomials, padded generator families, size-bounded
polynomials, and the predicates that equations cut out points and that law polynomials
represent differences.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AdditionLawIdentities
open MvPolynomial NumberField Module

section PolynomialDecomposition
variable {k : Type} [Field k] {r : ℕ}

def diagonal2 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def crossDerivTerm (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  diagonal2 (pderiv (Sum.inl m) (lam i)) * diagonal2 (lam o) - diagonal2 (lam i) * diagonal2 (pderiv (Sum.inl m) (lam o))

def cotangentPairing (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (crossDerivTerm lam o i m) * D (x m)

def leftWeight : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def rightVariableWeight : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def IsBihomogeneous (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous leftWeight d ∧ p.IsWeightedHomogeneous rightVariableWeight e

def bihomComponent (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent rightVariableWeight e (weightedHomogeneousComponent leftWeight d p)

variable {ι₁ : Type} {m : ℕ}

def paddedGenerators (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => diagonal2 (law j o) ^ 2 * X b ^ (2 * g - 2 * (diagonal2 (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def lossWeight (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (diagonal2 (law j o)).totalDegree)

def weightedCrossSum [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, lossWeight g o law a j * crossDerivTerm (law j) o i l


theorem aeval_diagonal {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (diagonal2 p) = aeval (Sum.elim x x) p := by
  unfold diagonal2
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem totalDegree_diagonal_le {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (diagonal2 p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold diagonal2
  rw [hh]
  exact totalDegree_rename_le _ _

theorem IsBihomogeneous.isHomogeneous2 {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : IsBihomogeneous p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [leftWeight, rightVariableWeight]

theorem IsBihomogeneous.diagonal_isHomogeneous {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : IsBihomogeneous p d e) :
    (diagonal2 p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : diagonal2 p = rename (Sum.elim id id) p := by
    unfold diagonal2
    rw [hh]
  rw [this]
  exact hp.isHomogeneous2.rename_isHomogeneous

end PolynomialDecomposition

def IsSizeBounded {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ coeffHeight2 p ≤ C * s

section Laws
variable (S : ProductCompatibility) {m n : ℕ}

def ZerosArePoints (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.RationalPoint2 S.E, P.Has2 y

def LawRepresentsDifference {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.RationalPoint2 S.E) x y, P.On2 σ → Q.On2 σ → P.Has2 x → Q.Has2 y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).Has2 fun l => aeval (Sum.elim x y) (law j l)

end Laws
end ArithmeticResults.LogCotangent2.AdditionLawIdentities
