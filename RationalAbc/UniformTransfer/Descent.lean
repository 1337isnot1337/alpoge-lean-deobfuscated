import RationalAbc.UniformTransfer.Pointwise

/-!
# Descending vanishing from the extended system

`vanishing_transfer` proves `VanishingTransfer` from the two hypotheses
`StageLift` and `SubstitutionDescent`. The original test asks that every
polynomial in the last space of the null filtration vanish at the Witt
point of z. Stage j + 1 is stage j plus stageIncrement … j, so by
induction it suffices to treat an element P of the stage-(j + 1)
increment, stageIncrement … j, for j < s.

Substitute each old variable by itself times a truncated inverse power
series in the homogenizing coordinates, and homogenize to the degree
p^(n-1) E_j for the stage degree bound E_j. By `StageLift`, the image lies
in stage j + 1 of the extended filtration. By the hypothesis of
`VanishingTransfer`, it therefore vanishes at every compatible
representative of the extended point modulo p^n. Such a representative
exists because p does not divide q (`exists_compatibleRepresentative`).
By `SubstitutionDescent`, its vanishing gives vanishing of P at z.

StageLift.lean and SubstitutionDescent.lean prove the two hypotheses.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.UniformTransfer

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

-- Project 11 · P.M69338 · lines 11–25
-- Weights of the extended coordinates: the rounded weight on old
-- coordinates, one on the homogenizing coordinate and zero on factors.
def coordinateWeights (n k : ℕ) (τ : ι → ℝ) : ExtendedVariables ι φ s → ℝ
  | Sum.inl l => roundedWeight n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def homogenizingCoordinate (n : ℕ) (hn : 0 < n) : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) :=
  ⟨(homogenizingVariable, 0), hn⟩

def coordinateDegrees (n k : ℕ) (τ : ι → ℝ) : ExtendedVariables ι φ s → ℕ
  | Sum.inl l => roundedWeight n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weightedDegree (n k : ℕ) (τ : ι → ℝ) (a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) =>
    coordinateDegrees n k τ v.1.1 * p ^ v.1.2) a

-- Project 11 · P.M69338 · lines 27–34
-- Homogenize to weighted degree N with the first homogenizing coordinate.
-- At stage bound E the degree is p^(n-1) E.
def homogenizeToDegree (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (homogenizingCoordinate n hn) (N - weightedDegree p n k τ a)) (F.coeff a)

def homogenizeToStage (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) :=
  homogenizeToDegree p K n k hn τ (p ^ (n - 1) * E) F

-- Project 11 · P.M69338 · lines 36–47
-- The Witt vector with zero head and the higher homogenizing coordinates as
-- tail, the truncated series for (1 + tail)^(-m), and the substitution of
-- each old variable l by itself times that series with m its rounded weight.
def homogenizingTail (n : ℕ) : WittVector p (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(homogenizingVariable, j), h.2⟩ else 0

def truncatedInversePower (n m : ℕ) :
    WittVector p (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    homogenizingTail (ι := ι) (φ := φ) (s := s) p K n ^ i

def extendedSubstitution (n k : ℕ) (τ : ι → ℝ) :
    WittCoordinatePolynomial K (fun _ : ι => n) →ₐ[K]
      WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) :=
  evalWitt K (fun _ : ι => n) (fun l =>
    wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l) *
      truncatedInversePower p K n (roundedWeight n k τ l))

-- Project 11 · P.M69338 · line 49
def stageDegreeBound (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(weightDenominator n k : ℝ) * γ j⌉₊ + n * k

-- Project 11 · P.M69338 · lines 51–67
-- The relations and factor powers of the original and extended tests.
def relationFamily (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ i)

def liftedFactorPowers (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n :=
  fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def extendedRelationFamily (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    WittFamily p (ExtendedRelations κ φ s)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n) :=
  fun i => aeval (wittVariables p (fun _ : ExtendedVariables ι φ s => n) (PrimeFieldClosure p))
    (extendedRelations n k τ ρ u i)

def extendedFactorPowers (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ExtendedVariables ι φ s => n :=
  fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (X (factorSlot s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

-- Project 11 · P.M69338 · lines 74–80
-- Polynomials of weighted degree at most N, or exactly N.
def weightedDegreeAtMost (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :=
  restrictSupport K {a | weightedDegree p n k τ a ≤ N}

def weightedDegreeExact (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :=
  restrictSupport K {a | weightedDegree p n k τ a = N}

-- Project 11 · P.M69338 · lines 82–85
-- Set the first homogenizing coordinate to one.
open Classical in
def dehomogenize (n : ℕ) (hn : 0 < n) :
    WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) →ₐ[K]
      WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) :=
  aeval fun v => if v = homogenizingCoordinate n hn then 1 else X v

-- Project 11 · P.M69338 · lines 87–96
-- Weight one on the factor coordinates, the p^(n-1)-th power of the head
-- homogenizing coordinate, and the variables with the homogenizing
-- variable replaced by one plus the tail.
def factorCoordinateWeight : ExtendedVariables ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def homogenizingPower (n : ℕ) (hn : 0 < n) : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n) :=
  X (homogenizingCoordinate n hn) ^ p ^ (n - 1)

def specializedVariables (n : ℕ) :
    WittFamily p (ExtendedVariables ι φ s) (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + homogenizingTail p K n
  | l => wittVariables p (fun _ : ExtendedVariables ι φ s => n) K l

end

-- Project 11 · P.M69338 · line 100
def extendedDegreeBound (n k : ℕ) : ℕ := 3 * weightDenominator n k * k ^ 3

-- Project 11 · P.M87160 · lines 32–38
-- The space added at stage j + 1 of the null filtration.
def stageIncrement {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) :=
  weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ relationSpace p _ n k r ⊔ nullFiltration p _ n k r τ γ U j) *
      weightAtMost p _ _ 1 k

-- Project 11 · P.M39741 · lines 60–73
-- Assume 0 < J, the selection input at height J, the cardinalities at most
-- k, 0 < n ≤ k and s ≤ k.
-- For P in the stage-(i + 1) increment (stageIncrement … i) with i < s, its
-- substitution has weight at most E_i for the coordinate weights, and its
-- homogenization at E_i lies in stage i + 1 of the extended filtration.
def StageLift : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hn : 0 < n),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
    ∀ {Q₀ : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
      {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}, 0 < J →
    SelectionInput s k Q₀ J z ρ u g τ γ → ∀ (p : ℕ) [Fact p.Prime] {i : ℕ}, i < s →
    ∀ {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n},
    P ∈ stageIncrement p n k (relationFamily p n ρ) τ γ (liftedFactorPowers p n u g) i →
    extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ P ∈
        weightAtMost p _ (PrimeFieldClosure p) (coordinateWeights (s := s) n k τ) (stageDegreeBound n k γ i) ∧
      homogenizeToStage (s := s) p (PrimeFieldClosure p) n k hn τ (stageDegreeBound n k γ i)
          (extendedSubstitution (s := s) p (PrimeFieldClosure p) n k τ P) ∈
        nullFiltration p (PrimeFieldClosure p) n (extendedSize k) (extendedRelationFamily (s := s) p n k τ ρ u)
          (extendedWeights (s := s) n k τ u) (extendedThreshold k γ) (extendedFactorPowers (s := s) p n g) (i + 1)

-- Project 11 · P.M69435 · lines 158–168
-- Let 0 < n and p prime. Suppose p does not divide q and the substitution
-- of P has weight at most E for the coordinate weights. If its
-- homogenization at E vanishes at one compatible representative of the
-- extended point, then P vanishes at z.
def SubstitutionDescent : Prop :=
  ∀ {ι φ : Type} {s n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    ∀ (E : ℕ) {P : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι => n)},
    extendedSubstitution (s := s) (φ := φ) p (PrimeFieldClosure p) n k τ P ∈
      weightAtMost p _ (PrimeFieldClosure p) (coordinateWeights (s := s) n k τ) E →
    ∀ {z' : ExtendedVariables ι φ s → ℤ},
    CompatibleRepresentative q ((p : ℤ) ^ n) (extendedPoint n k q J z u) (extendedExponents n k q J τ z u) z' →
    evalWitt (PrimeFieldClosure p) _ (integerWittPoint p (PrimeFieldClosure p) z')
      (homogenizeToStage (s := s) p (PrimeFieldClosure p) n k hn τ E
        (extendedSubstitution (s := s) p (PrimeFieldClosure p) n k τ P)) = 0 →
    evalWitt (PrimeFieldClosure p) _ (integerWittPoint p (PrimeFieldClosure p) z) P = 0

-- Project 11 · P.M20350 · lines 12–23
private theorem nullFiltration_mono {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n} :
    Monotone (nullFiltration p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

-- Since p does not divide q, each q^e is invertible modulo p^n.
private theorem exists_compatibleRepresentative {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, CompatibleRepresentative q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

-- Project 11 · P.M20350 · lines 27–52
-- Induct on the stage. Each element of stage j + 1 is a sum of an element
-- of stage j and an element of the stage increment.
theorem vanishing_transfer (lift : StageLift) (descent : SubstitutionDescent) : VanishingTransfer := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs Q₀ J z ρ u g τ γ q hJ hC p hp hpq hVanish
  obtain ⟨z', hz'⟩ := exists_compatibleRepresentative (n := n) hp.out hpq (extendedPoint n k q J z u)
    (extendedExponents n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ nullFiltration p (PrimeFieldClosure p) n k (relationFamily p n ρ) τ γ
      (liftedFactorPowers p n u g) j,
      evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeFieldClosure p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, hStage⟩ := lift hn hι hκ hφ hnk hs hJ hC p (by omega) hb
    exact descent k hn J z u τ hpq _ hle hz'
      (hVanish z' hz' _ (nullFiltration_mono (by omega : j + 1 ≤ s) hStage))

end RationalAbcReading.UniformTransfer
