import RationalAbc.Auxiliary.Basic

/-!
# Transporting the frame through evaluation

A frame acts by multiplication by a two-by-two matrix of Witt vectors.
To apply it over a larger ring, first map its entries along the scalar
inclusion. This commutes with a further algebra map. Truncation then
shows that a change of frame depends only on the visible coefficients.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

-- Project 11 · Q.M97701 · lines 11–12
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

-- Project 11 · Q.M97701 · lines 24–34
-- Algebra maps preserve the embedded base-ring coefficients.
theorem map_mapCoefficients (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (mapCoefficients p k S c) = mapCoefficients p k S' c := by
  ext j; simp [mapCoefficients]

theorem map_applyFrame (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (applyFrame B z i) =
      applyFrame B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [applyFrame, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_mapCoefficients]

theorem map_unitVector (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (unitVector p y) = unitVector p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [unitVector, h]

-- Project 11 · Q.M97701 · lines 38–46
theorem applyFrame_mul (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    applyFrame B' (applyFrame B z) = applyFrame (B' * B) z := by
  simp only [applyFrame, Matrix.mulVec_mulVec, Matrix.map_mul]

theorem applyFrame_one (z : Fin n → WittVector p S) :
    applyFrame (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [applyFrame]

theorem applyFrame_add (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    applyFrame B (fun i => z i + z' i) = fun i => applyFrame B z i + applyFrame B z' i :=
  Matrix.mulVec_add _ z z'

-- Project 11 · Q.M97701 · lines 61–65
theorem truncate_applyFrame {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (applyFrame B z i) = WittVector.truncate m (applyFrame B z' i) := by
  simp only [applyFrame, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

section ThreeFrames

-- Project 11 · P.M34780 · lines 12–37
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

-- The three matrices fix the pair, swap its entries, or subtract the second entry from the first.
def testFrame (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def inverseFrame (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem testFrame_mul_inverse (A : Type) [CommRing A] (v : Fin 3) : testFrame A v * inverseFrame A v = 1 := by
  fin_cases v
  · simp [testFrame, inverseFrame]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [testFrame, inverseFrame]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [testFrame, inverseFrame]

theorem testFrame_pair {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    applyFrame (testFrame (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [testFrame, applyFrame, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

-- The first two entries of the original seven-tuple are exactly the framed pair.
theorem map_vanishingPoint {S : Type} [CommRing S] [Algebra K S]
    (φ : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    mapFamily φ (vanishingPoint p K m v e) = applyFrame (testFrame (WittVector p K) v)
      ![mapFamily φ (wittVariables p _ K) 1 ^ e * mapFamily φ (wittVariables p _ K) 2,
        mapFamily φ (wittVariables p _ K) 0] := by
  rw [testFrame_pair]
  funext i
  fin_cases v <;> fin_cases i <;> simp [vanishingPoint, substitutionTuple, mapFamily]

end ThreeFrames

end RationalAbcReading.Auxiliary
