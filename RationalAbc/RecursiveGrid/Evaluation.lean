import RationalAbc.RecursiveGrid.ShiftData
import RationalAbc.Auxiliary.Frames
import RationalAbc.Weights.DegreeBound

/-!
# Evaluating all Witt digits

Project 11, Q.M97701. Reading of Alpöge–Anonymous–Claude.
Witt vectors supply values for every digit of the polynomial.
Substitution commutes with coefficient maps, and only the indicated
truncation matters when the support is bounded. The frame identities
are shared with RationalAbc.Auxiliary.Frames.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open RationalAbcReading.Auxiliary (map_mapCoefficients map_unitVector)
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem evaluateDigits_X (z : Fin n → WittVector p S) (v : Digit n) : evaluateDigits k z (X v) = (z v.1).coeff v.2 := by
  simp [evaluateDigits]
theorem map_evaluateDigits (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (Digit n) k) :
    φ (evaluateDigits k z P) = evaluateDigits k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (evaluateDigits k z) = evaluateDigits k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [evaluateDigits]
  exact DFunLike.congr_fun this P
theorem map_digitVariables (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (evaluateDigits k z : MvPolynomial (Digit n) k →+* S) (digitVariables p k i) = z i := by
  ext j; simp [evaluateDigits, digitVariables]
theorem map_unitSubstitution (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : Digit n → S) (i : Fin n) :
    WittVector.map φ (unitSubstitution p e i0 y i) = unitSubstitution p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [unitSubstitution, h, map_unitVector]
theorem evaluateDigits_variables (P : MvPolynomial (Digit n) k) : evaluateDigits k (digitVariables p k) P = P := by
  have : evaluateDigits k (digitVariables p k) = AlgHom.id k (MvPolynomial (Digit n) k) := by
    ext v : 1; simp [evaluateDigits, digitVariables]
  rw [this]; rfl
theorem evaluateDigits_eq_of_truncate {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (Digit n) k}
    (hP : P ∈ supported k {v : Digit n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    evaluateDigits k z P = evaluateDigits k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (evaluateDigits k z : MvPolynomial (Digit n) k →+* S))
    (f₂ := (evaluateDigits k z' : MvPolynomial (Digit n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [evaluateDigits]
  · intro v hv _
    simpa [evaluateDigits] using truncate_eq_iff.1 (h v.1) v.2 (hP hv)
end RationalAbcReading.Preliminary.GridShift
