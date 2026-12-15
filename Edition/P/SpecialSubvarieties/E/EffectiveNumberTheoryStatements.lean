/- Reading edition
Defines quantitative prime distribution and primitive root statements, Euclidean division
criteria, imaginary quadratic class group classifications, idoneal number conjectures and
bounds for compositeness witnesses.
-/

import Mathlib
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def logarithmicIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

def logAbsDiscriminant (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(discr K : ℝ)|

def primeIdealCountingBound (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : ℝ), 2 ≤ x →
    |(primeIdealCount (K := K) Set.univ x : ℝ) - logarithmicIntegral x| ≤
      C * √x * (logAbsDiscriminant K + Module.finrank ℚ K * Real.log x)

def conjugacyClassDensity {G : Type} [Group G] (σ : G) : ℝ :=
  ({τ | IsConj σ τ}.ncard : ℝ) / (Nat.card G : ℝ)

def chebotarevCountingBound (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(primeIdealCount (frobeniusPrimes σ) x : ℝ) - conjugacyClassDensity σ * logarithmicIntegral x| ≤
      C * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x)

def leastFrobeniusPrimeBound (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)), 1 < Module.finrank ℚ L →
    ∃ v ∈ frobeniusPrimes σ, (Ideal.absNorm v.asIdeal).Prime ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * logAbsDiscriminant L ^ 2

def leastPrimeInProgressionBound (C : ℝ) : Prop :=
  ∀ q a : ℕ, 3 < q → a.Coprime q →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ (p : ℝ) ≤ C * (q.totient * Real.log q) ^ 2

def leastPrimeOutsideSubgroupBound (C : ℝ) : Prop :=
  ∀ (q : ℕ) (H : Subgroup (ZMod q)ˣ), 3 ≤ q → H ≠ ⊤ →
    ∃ (p : ℕ) (u : (ZMod q)ˣ), p.Prime ∧ (u : ZMod q) = p ∧ u ∉ H ∧
      (p : ℝ) ≤ C * Real.log q ^ 2

def leastQuadraticNonresidueBound (C : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ n : ℕ, ¬ IsSquare (n : ZMod q) ∧ (n : ℝ) ≤ C * Real.log q ^ 2

def primitiveRootPrimes (a : ℤ) : Set ℕ := {p | p.Prime ∧ orderOf (a : ZMod p) = p - 1}

def artinPrimitiveRootConjecture : Prop := ∀ a : ℤ, a ≠ -1 → ¬ IsSquare a → (primitiveRootPrimes a).Infinite

def primitiveRootDensity (h : ℕ) (a₁ : ℤ) : ℝ :=
  (∏' q : Nat.Primes, if (q : ℕ) ∣ h then 1 - 1 / (((q : ℕ) : ℝ) - 1)
      else 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) *
    (if a₁ % 4 = 1 then
      1 - (ArithmeticFunction.moebius a₁.natAbs : ℝ) * ∏ q ∈ a₁.natAbs.primeFactors,
        (if q ∣ h then 1 / ((q : ℝ) - 2) else 1 / ((q : ℝ) ^ 2 - q - 1))
    else 1)

def primitiveRootCountingBound (C : ℝ) : Prop :=
  ∀ (a a₁ b : ℤ) (h : ℕ), a ≠ -1 → ¬ IsSquare a → IsGreatest {k : ℕ | ∃ c : ℤ, a = c ^ k} h →
    Squarefree a₁ → a = a₁ * b ^ 2 →
    0 < primitiveRootDensity h a₁ ∧ ∀ x : ℝ, 3 ≤ x →
      |({p ∈ primitiveRootPrimes a | (p : ℝ) ≤ x}.ncard : ℝ) - primitiveRootDensity h a₁ * (x / Real.log x)| ≤
        C * x * (Real.log (Real.log x) + Real.log |(a : ℝ)|) / Real.log x ^ 2

def numberFieldPrimitiveRootDensity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), a ≠ 0 → ¬ IsOfFinOrder a →
    ∃ δ : ℝ, HasSum (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) /
        Module.finrank K (Polynomial.X ^ n - Polynomial.C (a : K)).SplittingField) δ ∧
      Tendsto (fun x : ℝ => (primeIdealCount {v : HeightOneSpectrum (𝓞 K) |
          orderOf (Ideal.Quotient.mk v.asIdeal a) = Ideal.absNorm v.asIdeal - 1} x : ℝ) /
        (x / Real.log x)) atTop (𝓝 δ)

def surjectiveUnitReductionLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Infinite (𝓞 K)ˣ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    δ * (x / Real.log x) ≤ primeIdealCount {v : HeightOneSpectrum (𝓞 K) | Function.Surjective
      (Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom)} x

def euclideanOfPrincipalInfiniteUnits : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsPrincipalIdealRing (𝓞 K) → Infinite (𝓞 K)ˣ →
    ∃ φ : 𝓞 K → ℕ, ∀ a b : 𝓞 K, b ≠ 0 → ∃ q r : 𝓞 K, a = b * q + r ∧ (r = 0 ∨ φ r < φ b)

def quadraticDiscrsOfClassNumber (h : ℕ) : Set ℕ :=
  {d | ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ discr K = -(d : ℤ) ∧ classNumber K = h}

def quadraticDiscrsOfExponentDividing (e : ℕ) : Set ℕ :=
  {d | ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ discr K = -(d : ℤ) ∧ ∀ c : ClassGroup (𝓞 K), c ^ e = 1}

def quadraticClassNumberLowerBound (c : ℝ) : Prop :=
  ∀ d h : ℕ, 16 ≤ d → d ∈ quadraticDiscrsOfClassNumber h → c * √(d : ℝ) / Real.log (Real.log d) ≤ h

def classNumberOneClassification : Prop := quadraticDiscrsOfClassNumber 1 =
  {3, 4, 7, 8, 11, 19, 43, 67, 163}

def classNumberTwoClassification : Prop := quadraticDiscrsOfClassNumber 2 =
  {15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403,
    427}

def classNumberThreeClassification : Prop := quadraticDiscrsOfClassNumber 3 =
  {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907}

def classNumberFourClassification : Prop := ∀ d : ℕ, d ∈ quadraticDiscrsOfClassNumber 4 ↔ d ∈
  [39, 55, 56, 68, 84, 120, 132, 136, 155, 168, 184, 195, 203, 219, 228, 259, 280, 291, 292,
    312, 323, 328, 340, 355, 372, 388, 408, 435, 483, 520, 532, 555, 568, 595, 627, 667, 708,
    715, 723, 760, 763, 772, 795, 955, 1003, 1012, 1027, 1227, 1243, 1387, 1411, 1435, 1507,
    1555]

def classNumberTable : List (ℕ × ℕ × ℕ) :=
  [(1, 9, 163), (2, 18, 427), (3, 16, 907), (4, 54, 1555), (5, 25, 2683), (6, 51, 3763), (7,
    31, 5923), (8, 131, 6307), (9, 34, 10627), (10, 87, 13843), (11, 41, 15667), (12, 206,
    17803), (13, 37, 20563), (14, 95, 30067), (15, 68, 34483), (16, 322, 31243), (17, 45,
    37123), (18, 150, 48427), (19, 47, 38707), (20, 350, 58507), (21, 85, 61483), (22, 139,
    85507), (23, 68, 90787), (24, 511, 111763), (25, 95, 93307), (26, 190, 103027), (27, 93,
    103387), (28, 457, 126043), (29, 83, 166147), (30, 255, 134467), (31, 73, 133387), (32,
    708, 164803), (33, 101, 222643), (34, 219, 189883), (35, 103, 210907), (36, 668, 217627),
    (37, 85, 158923), (38, 237, 289963), (39, 115, 253507), (40, 912, 260947), (41, 109,
    296587), (42, 339, 280267), (43, 106, 300787), (44, 691, 319867), (45, 154, 308323), (46,
    268, 462883), (47, 107, 375523), (48, 1365, 335203), (49, 132, 393187), (50, 345,
    389467), (51, 159, 546067), (52, 770, 439147), (53, 114, 425107), (54, 427, 532123), (55,
    163, 452083), (56, 1205, 494323), (57, 179, 615883), (58, 291, 586987), (59, 128,
    474307), (60, 1302, 662803), (61, 132, 606643), (62, 323, 647707), (63, 216, 991027),
    (64, 1672, 693067), (65, 164, 703123), (66, 530, 958483), (67, 120, 652723), (68, 976,
    819163), (69, 209, 888427), (70, 560, 811507), (71, 150, 909547), (72, 1930, 947923),
    (73, 119, 886867), (74, 407, 951043), (75, 237, 916507), (76, 1075, 1086187), (77, 216,
    1242763), (78, 561, 1004347), (79, 175, 1333963), (80, 2277, 1165483), (81, 228,
    1030723), (82, 402, 1446547), (83, 150, 1074907), (84, 1715, 1225387), (85, 221,
    1285747), (86, 472, 1534723), (87, 222, 1261747), (88, 1905, 1265587), (89, 192,
    1429387), (90, 801, 1548523), (91, 214, 1391083), (92, 1248, 1452067), (93, 262,
    1475203), (94, 509, 1587763), (95, 241, 1659067), (96, 3283, 1684027), (97, 185,
    1842523), (98, 580, 2383747), (99, 289, 1480627), (100, 1736, 1856563)]

def classNumberTableCorrectUpTo (H : ℕ) : Prop :=
  ∀ r ∈ classNumberTable, r.1 ≤ H → (quadraticDiscrsOfClassNumber r.1).ncard = r.2.1 ∧ IsGreatest (quadraticDiscrsOfClassNumber r.1) r.2.2

def exponentDividingTwoClassification : Prop := ∀ d : ℕ, d ∈ quadraticDiscrsOfExponentDividing 2 ↔ d ∈
  [3, 4, 7, 8, 11, 15, 19, 20, 24, 35, 40, 43, 51, 52, 67, 84, 88, 91, 115, 120, 123, 132,
    148, 163, 168, 187, 195, 228, 232, 235, 267, 280, 312, 340, 372, 403, 408, 420, 427, 435,
    483, 520, 532, 555, 595, 627, 660, 708, 715, 760, 795, 840, 1012, 1092, 1155, 1320, 1380,
    1428, 1435, 1540, 1848, 1995, 3003, 3315, 5460]

def exponentDiscrCountAndMaximum (e n m : ℕ) : Prop := (quadraticDiscrsOfExponentDividing e).ncard = n ∧ IsGreatest (quadraticDiscrsOfExponentDividing e) m

def isIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ∀ m x y : ℕ, 1 < m → Odd m → m.Coprime n → x.Coprime y → m = x ^ 2 + n * y ^ 2 →
    (∀ u v : ℕ, m = u ^ 2 + n * v ^ 2 → u = x ∧ v = y) → m.Prime

def idonealNumbers : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40,
    42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168,
    177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840,
    1320, 1365, 1848]

def idonealNumberClassification : Prop := ∀ n : ℕ, isIdoneal n ↔ n ∈ idonealNumbers

def idonealTripleSumClassification : Prop :=
  ∀ n : ℕ, (0 < n ∧ ¬ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a) ↔
    n ∈ idonealNumbers

def millerRabinWitnessBound (C : ℝ) : Prop :=
  ∀ n s d : ℕ, 1 < n → Odd n → ¬ n.Prime → Odd d → n - 1 = 2 ^ s * d →
    ∃ a : ℕ, 2 ≤ a ∧ a < n ∧ (a : ℝ) ≤ C * Real.log n ^ 2 ∧ (a : ZMod n) ^ d ≠ 1 ∧
      ∀ r < s, (a : ZMod n) ^ (2 ^ r * d) ≠ -1

end

end Deduction2
