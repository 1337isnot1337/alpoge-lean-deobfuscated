/- Reading edition
Builds block binomial shift matrices of determinant one, describes their action
coordinatewise, and shows unit-determinant linear maps preserve nondegeneracy and cone
sums of pairs.
-/

module
public import P.Zeta.C.ConeShearInvariance
public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShearInvariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem binomial_matrix_det_eq_one (r : ℕ) (u : ℤ) : (pascalShiftMatrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pascalShiftMatrix]
  · intro i l hli
    simp [pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def blockBinomialMatrix (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => pascalShiftMatrix r u).submatrix Prod.swap Prod.swap

theorem blockBinomialMatrix_det_eq_one (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (blockBinomialMatrix Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => pascalShiftMatrix r u)
  rw [blockBinomialMatrix, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [binomial_matrix_det_eq_one]

theorem blockBinomial_mulVec_apply {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((blockBinomialMatrix Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = binomialMatrix (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockBinomialMatrix, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem blockBinomial_map_det_eq_one (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((blockBinomialMatrix Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (blockBinomialMatrix Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (blockBinomialMatrix Φ r u)
    from rfl, ← RingHom.map_det, blockBinomialMatrix_det_eq_one, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nondegenerate_mulVec_of_unit_det {N : ℕ} [NeZero N] {E₁ E₂ : SampleDomain → σ → ZMod N} (h : Uniform2 fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : Uniform2 fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  Locality.nondegenerate_comp_equiv h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem nondegenerate_shear4 {N : ℕ} [NeZero N] {E₁ E₂ : SampleDomain → σ → ZMod N} (h : Uniform2 fun o => (E₁ o, E₂ o)) :
    Uniform2 fun o => (E₁ o, E₁ o + E₂ o) :=
  Locality.nondegenerate_comp_equiv h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem finset_box_sum_cone_eq_prod_cone (S : Scheme2 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → ProfileFamily r)
    (hb : ∀ φ i, IsDecreasingProfile n (b φ i)) {E : SampleDomain → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) :
    (coneSum Finset.univ fun φ => Cone.coneSum2 S n (b φ) fun o l => E o (φ, l)) =
      Cone.coneSum2 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, hFlatCone, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), layeredDigitSum S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hb q.1 q.2))
  rw [Cone.coneSum2, hFlatCone.finsetBoxSum_prod hu]
  rfl

theorem cone_mulVec_shear_eq (S : Scheme2 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : SampleDomain → σ → ZMod (p ^ n)}
    (h : Uniform2 fun o => (F₁ o, F₂ o)) :
    Cone.coneSum2 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.coneSum2 S n A (fun o => M *ᵥ F₂ o) =
      Cone.coneSum2 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.coneSum2 S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [cone_add_eq_cone_add_sum S hA (nondegenerate_mulVec_of_unit_det h M hM)]
  simp only [Matrix.mulVec_add]

theorem graded_flag_binomial_invariance {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → ProfileFamily r) (ha : ∀ φ, IsDecreasingTable n (a φ)) {E₁ E₂ : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : Uniform2 fun o => (E₁ o, E₂ o)) (v : IntegralProjectivePoint) :
    GradedFlag.nodeFrameSum (w := w) P n a E₁ v ⊞₂ GradedFlag.nodeFrameSum (w := w) P n a E₂ v =
      GradedFlag.nodeFrameSum (w := w) P n a E₁ v ⊞₂ GradedFlag.nodeFrameSum (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold GradedFlag.nodeFrameSum
  split_ifs with h7
  · have h₁ : Uniform2 E₁ := Locality.nondegenerate_fst_of_pair h
    have h₂ : Uniform2 E₂ := Locality.nondegenerate_snd_of_pair h
    have h₃ : Uniform2 fun o => E₁ o + E₂ o := Locality.nondegenerate_snd_of_pair (nondegenerate_shear4 h)
    cases v with
    | none =>
      simp only [nodeShellPoint, infinityShellPoint]
      rw [finset_box_sum_cone_eq_prod_cone _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        finset_box_sum_cone_eq_prod_cone _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        finset_box_sum_cone_eq_prod_cone _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), IsDecreasingProfile n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := cone_add_eq_cone_add_sum (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [nodeShellPoint, finiteShellPoint]
      set M := (blockBinomialMatrix Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with hMDef
      have hM : IsUnit M.det := by rw [hMDef, blockBinomial_map_det_eq_one]; exact isUnit_one
      have key : ∀ E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.coneSum2 (w.sys P h7) n (a φ) fun o => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.coneSum2 (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [hMDef, blockBinomial_mulVec_apply]
      have hu : ∀ {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, Uniform2 E → Uniform2 fun o => M *ᵥ E o :=
        fun hE => Locality.nondegenerate_comp_equiv hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, IsDecreasingProfile n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, finset_box_sum_cone_eq_prod_cone _ a hb (hu h₁), finset_box_sum_cone_eq_prod_cone _ a hb (hu h₂), finset_box_sum_cone_eq_prod_cone _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), IsDecreasingProfile n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := cone_mulVec_shear_eq (w.sys P h7) hA M hM h
      exact t1
  · rfl

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShearInvariance
