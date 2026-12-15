/- Reading edition
Shows binomial shear matrices and their block versions have determinant one, so shearing
preserves nondegenerate inputs, and expresses Gram data of sheared node frame sums.
-/

module
public import P.Zeta.U.UnimodularTransformGramBounds
public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

open Matrix AuxiliaryTheory.CoordinateModels

private theorem binomialShear_det (r : ℕ) (u : ℤ) : (pascalShiftMatrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pascalShiftMatrix]
  · intro i l hli
    simp [pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def blockBinomialShear (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => pascalShiftMatrix r u).submatrix Prod.swap Prod.swap

private theorem blockBinomialShear_det (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (blockBinomialShear Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => pascalShiftMatrix r u)
  rw [blockBinomialShear, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [binomialShear_det]

private theorem blockBinomialShear_mulVec {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = binomialMatrix (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockBinomialShear, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem nondegenerate_mulVec_of_unit {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : SampleDomain → σ → ZMod N} (hE : Uniform2 E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    Uniform2 fun ω => M *ᵥ E ω :=
  Locality.nondegenerate_comp_equiv hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem blockBinomialShear_cast_det (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (blockBinomialShear Φ r u)
    from rfl, ← RingHom.map_det, blockBinomialShear_det, map_one]

private theorem cone_sum_eq_blockShear {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → ProfileFamily r) (ha : ∀ φ i, IsDecreasingProfile n (a φ i))
    {E : SampleDomain → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) (u : ℤ) :
    (coneSum Finset.univ fun φ => Cone.coneSum2 S n (a φ) fun ω => binomialMatrix (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.coneSum2 S n (fun q => a q.1 q.2) fun ω => (blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : Uniform2 fun ω => (blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    nondegenerate_mulVec_of_unit hE _ (by rw [blockBinomialShear_cast_det]; exact isUnit_one)
  obtain ⟨ℒ, hFamily, hmem, -, -⟩ :=
    S.exists_common_flat_orthogonal_cone (E := fun q ω => ((blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), layeredDigitSum S n (a q.1 q.2)
      (fun ω => ((blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha q.1 q.2))
  rw [Cone.coneSum2, hFamily.finsetBoxSum_prod hu]
  refine finsetBoxSum_congr fun φ _ => ?_
  rw [Cone.coneSum2]
  refine finsetBoxSum_congr fun i _ => ?_
  simp only [blockBinomialShear_mulVec]

theorem gram_nodeFrameSum_shear {w : ZeroEstimates.Setup2} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → ProfileFamily r) (ha : ∀ φ i, IsDecreasingProfile n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : IsDecreasingProfile n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (u : ℤ)
    {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (GradedFlag.nodeFrameSum (w := w) P n a E (some u)) (partitionValue (w.core P).W' V) ≤
      pairing2 (Cone.coneSum2 (w.sys P hP) n (fun _ => s) E) (partitionValue (w.core P).W' V) := by
  have hConeEq : GradedFlag.nodeFrameSum (w := w) P n a E (some u) = Cone.coneSum2 (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (blockBinomialShear Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [GradedFlag.nodeFrameSum, hP, ↓reduceDIte]
    exact cone_sum_eq_blockShear (w.sys P hP) a ha hE u
  rw [hConeEq]
  have key := ZetaTheory.SelectedCoordinatePairs.gram_cone_unimodular_le (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (blockBinomialShear Φ r u)
    (by rw [blockBinomialShear_det, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end ZetaTheory.SieveParams.ShearedNodeEstimates
