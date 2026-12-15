/- Reading edition
Defines a construction lifting chart polynomials to Witt coordinates and formulates
sufficient conditions for auxiliary polynomial existence, including degree, nonvanishing,
rescaling, and Jacobian conditions.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials
open Fintype (card)

def zeroCoordIdx4 {ι : Type} (m : ℕ) (i : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def succCoordIdx {ι : Type} (m : ℕ) (v : ι × Fin m) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def homogenizeChart (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m) : Construction6.TruncWittPoly K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => zeroCoordIdx4 m (e.symm i)) (q.coeff b) *
    (∏ i, X (zeroCoordIdx4 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (Construction6.wittBlockWeight p i)
        b)) *
    ∏ v ∈ b.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b v

def boundedExponentSubmodule (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def reindexedPolynomialSystem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def jacobianDetConstantCoeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def clearedChartSubstitution (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m) (q :
        Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m) :
    Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (Construction6.wittBlockWeight p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (Construction6.chartLevelWeight p) b)) * ∏ v ∈ b.support, η v ^ b v

def DoubleExponentialBound : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def LowChartWeightCoeffVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), wittPowerSubstitutionProperties p K → chartWeightCountingInequality →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    Construction6.WittChartPoly (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, WeightedDegeneration (Construction6.chartLevelWeight p) (Construction6.chartLevelWeight p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * Construction6.chartLevelWeight p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      boundedExponentSubmodule p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    WeightedDegeneration (Construction6.chartLevelWeight p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, WeightedDegeneration (Construction6.wittBlockWeight p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (Construction6.wittMonomialSubstitution p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (Construction6.wittBlockWeight p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (clearedChartSubstitution p K D (W * p ^ m) (jacobianDetConstantCoeff (p := p) (reindexedPolynomialSystem e ρ)) η
          q).coeff b = 0

def HomogenizeChartSlotDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ boundedExponentSubmodule p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ D * p ^ m) →
    ∀ a ∈ (homogenizeChart p K e m D q).support, ∀ l, slotDegree p a l ≤ (D + 1) * p ^ m

def HomogenizeChartNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : Construction6.WittChartPoly (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ D * p ^ m) → q ≠ 0 →
      homogenizeChart p K e m D q ≠ 0

def HomogenizedVanishingOfChartVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      Construction6.WittChartPoly (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (Construction6.wittEval p K x (Matrix.of fun i j => pderiv j (reindexedPolynomialSystem e ρ i)).det).coeff
      0 ^ (2 * Construction6.chartLevelWeight p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (Construction6.wittEval p K x (reindexedPolynomialSystem e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : Construction6.WittChartPoly (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ D * p ^ (2 ^ l)) → WeightedDegeneration
      (Construction6.chartLevelWeight p) w q →
  (∀ b, (∃ i, Finsupp.weight (Construction6.wittBlockWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (clearedChartSubstitution p K D w (jacobianDetConstantCoeff (p := p) (reindexedPolynomialSystem e ρ)) η q).coeff b = 0) →
  jacobianSaturatedVanishing p (2 ^ l) K ρ (card ν * (l - y - 4)) (homogenizeChart p K e (2 ^ l) D q)

def HomogenizeChartWeightEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  Construction6.TrivialExponentReduction p K ∧ Construction6.CoprimeExponentReduction p K ∧ Construction6.UnitShiftReduction p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : Construction6.WittChartPoly (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ boundedExponentSubmodule p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ D * p ^ m) → WeightedDegeneration
      (Construction6.chartLevelWeight p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, WeightedDegeneration (Construction6.wittBlockWeight p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (Construction6.wittMonomialSubstitution p _ m e' i₀ q)) →
  ∀ e' ε N, IsAdmissibleRescaling p D W e' ε N →
    hasBoundedRescalingFormula p m K (homogenizeChart p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def ChartBoundsReduction : Prop := LowChartWeightCoeffVanishing → HomogenizeChartSlotDegreeBound → HomogenizeChartNonzero →
  HomogenizedVanishingOfChartVanishing → HomogenizeChartWeightEstimate → auxiliaryExistenceFromCounting

end ArithBounds.ProjectiveEstimates.OrderedLevels
