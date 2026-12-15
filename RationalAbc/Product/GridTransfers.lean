import RationalAbc.Product.Powers

/-!
# Restricting the three transfer statements to the chosen grid

Each statement depends on the grid only through its test expression.
A join of tests means intersection of their polynomial spaces. Fewer
grid points impose fewer conditions, so the full grid bounds imply
all the statements needed for the smaller grid.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

attribute [local instance] slotDecidableEq

-- Project 11 · P.M09895 · lines 55–56
section SlotGrid
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
-- Project 11 · P.M09895 · lines 61–62
variable {ι κ φ s k}
variable (κ)

-- Project 11 · P.M09895 · lines 76–80
open Classical in
def fullGridTest (i : Fin s) : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) :=
  .joinList (.atom (.atPoint (.inr (.inr (i, fun _ => 0))) (activeSlots κ i) (2 * slack k s)))
    ((Finset.univ : Finset (ι → Fin (fullGrid ι n s k + 1))).toList.map fun g =>
      .atom (.atPoint (.inr (.inr (i, g))) (activeSlots κ i) (2 * slack k s)))
end SlotGrid

-- Project 11 · P.M87160 · lines 47–72
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def MeetsTest (y : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ)
    (w : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))))
    (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ truncatedSpace p (slotDepth ι κ φ n s) (PrimeFieldClosure p) N,
      (⟨Q, h⟩ : truncatedSpace p (slotDepth ι κ φ n s) (PrimeFieldClosure p) N) ∈ truncatedConstraints p _ N y w

-- The copy of an original variable at stage i has the same depth.
variable (n) in
def copiedCoordinate (i : Fin s) (v : WittCoordIdx (fun _ : ι => n)) : WittCoordIdx (slotDepth ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def copyPolynomial (i : Fin s) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι => n) →ₐ[PrimeFieldClosure p] WittCoordinatePolynomial (PrimeFieldClosure p)
    (slotDepth ι κ φ n s) :=
  rename (copiedCoordinate (κ := κ) (φ := φ) n i)

def slotVariables : WittFamily p (Slot ι κ φ s) (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) :=
    wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p)

-- Subtract in the Witt ring before evaluating a monomial.
def copyDifference (i : Fin s) : WittFamily p ι (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) :=
  fun l => slotVariables (κ := κ) (φ := φ) (n := n) p (.inl l) -
      slotVariables (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

-- Project 11 · P.M87160 · lines 74–126 · adapted
-- Project 11 · P.M65210 · lines 24–88 · adapted
-- Parameterize the shared statements by the choice of test.
abbrev GridTests := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fin s → LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k)))

def fullTests : GridTests := fun _ κ _ _ _ _ n _ _ i => fullGridTest κ n i

def chosenTests [Parameters] : GridTests := fun _ κ _ _ _ _ n _ _ i => gridTest κ n i

-- A monomial in the relations is tested on the grid and at the base.
def RelationTransfer (test : GridTests) : Prop := CongruentPointMono →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        CongruentPoints p n y' (expandedPoint (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s))
        (weightA : ℝ),
      3 * slack k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 weightA → k * indexWeight p 1 B + weightA < N →
      MeetsTest p N y' (test ι κ φ n s k i ⊓ baseTest κ n)
          (embedPolynomial (κ := κ) (φ := φ) (s := s) p n
        (evalWitt (PrimeFieldClosure p) (fun _ : κ => n)
            (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

-- A large power of a lifted factor is tested on the grid and its own slot.
def FactorTransfer (test : GridTests) : Prop := CongruentPointMono →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        CongruentPoints p n y' (expandedPoint (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) (weightA : ℝ),
      0 ≤ gg → (gg + 3 * slack k s) * N < E → A ∈ weightAtMost p _ _ 1 weightA → k * (E : ℝ) + weightA < N →
      MeetsTest p N y' (test ι κ φ n s k i ⊓
          .atom (.atPoint (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + slack k s)))
        (embedPolynomial (κ := κ) (φ := φ) (s := s) p n
            (liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

-- Expand about the copy of the variables. The remainder satisfies the
-- grid test. Each retained term has small weight on every earlier stage.
def CopyTransfer (test : GridTests) : Prop := CongruentPointMono →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ),
        CongruentPoints p n y' (expandedPoint (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι => n))
        (A : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) (weightC weightA : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 weightC → A ∈ weightAtMost p _ _ 1 weightA → weightC + weightA < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * slack k s * N ∧
          copyPolynomial (κ := κ) (φ := φ) p i (wittDerivative p (PrimeFieldClosure p) J C) *
            evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (copyDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weightAtMost p _ _ 1 weightC ∧
          ∀ i' : Fin s, i' < i → copyPolynomial (κ := κ) (φ := φ) p i (wittDerivative p (PrimeFieldClosure p) J C) *
            evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (copyDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight (activeSlots κ i')) (2 * slack k s * N)) ∧
        MeetsTest p N y' (test ι κ φ n s k i) (embedPolynomial (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, copyPolynomial (κ := κ) (φ := φ) p i (wittDerivative p (PrimeFieldClosure p) J C) *
            evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (copyDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

-- Project 11 · P.M18003 · lines 12–63 · adapted
private theorem mem_test_joinList {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : truncatedSpace p dep (PrimeFieldClosure p) N} (x₀ : LatticeExpression (Constraint ι V)) (l : List (LatticeExpression
        (Constraint ι V))) :
    q ∈ truncatedConstraints p dep N y (LatticeExpression.joinList x₀ l) ↔ q ∈ truncatedConstraints p dep N y x₀ ∧ ∀ w ∈ l, q ∈ truncatedConstraints p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ truncatedConstraints p dep N y a ⊓ truncatedConstraints p dep N y (LatticeExpression.joinList x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Parameters]

private theorem fullGridTest_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ}
    (i : Fin s) :
    truncatedConstraints p (slotDepth ι κ φ n s) N y (fullGridTest κ n i) ≤
        truncatedConstraints p (slotDepth ι κ φ n s) N y (gridTest κ n i) := by
  intro q hq
  unfold fullGridTest at hq
  unfold gridTest
  rw [mem_test_joinList] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨embedGrid g, by simp, rfl⟩)

-- The proof of each full-grid statement is supplied explicitly.
theorem restrict_relations (hfull : RelationTransfer fullTests) : RelationTransfer chosenTests := by
  intro h ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk z ρ u p _ N
      y' hρ hy i B A weightA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := hfull h ι κ φ n s k hι hκ hφ hn hnk hsk
      z ρ u p N
      y' hρ hy i B A weightA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (fullGridTest_le i) _ hA⟩

theorem restrict_factors (hfull : FactorTransfer fullTests) : FactorTransfer chosenTests := by
  intro h ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk z ρ u p _ N
      y' hu hy i f gg E A weightA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := hfull h ι κ φ n s k hι hκ hφ hn hnk hsk z ρ u
      p N y'
      hu hy i f gg E A weightA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (fullGridTest_le i) _ hA⟩

theorem restrict_copies (hfull : CopyTransfer fullTests) : CopyTransfer chosenTests := by
  intro h ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk z ρ u p _ N
      y' hy i C A weightC weightA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      hfull h ι κ φ n s k hι hκ hφ hn hnk hsk z ρ u p N
          y' hy i C A weightC weightA
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, fullGridTest_le i hA⟩

end RationalAbcReading.Preliminary
