/- Reading edition
Proves complement basis decompositions, adjugate-based norm bounds for integer and
rational matrices, independent row selection, grid-cell distance bounds and lattice box
counts, then concentrates slowly varying functions near a base point.
-/

import Mathlib
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL.LinearAlgebraToolkit

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.GL

theorem sum_mul_apply_single_eq {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem dual_pairing_coords {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem complementBasisDecomposition_holds : ModularFiniteness.GL.complementBasisDecomposition := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let lambdaBasis := Module.finBasis ℚ Λ
  let complementBasis := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let lambdaCoord : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ lambdaBasis.repr.toLinearMap ∘ₗ P
  let coordMaps : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ complementBasis.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, lambdaCoord i (lambdaBasis a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [lambdaCoord, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have hShareZero : ∀ a i, lambdaCoord i (complementBasis a : Fin n → ℚ) = 0 := by
    intro a i
    simp [lambdaCoord, P, Submodule.projectionOnto_apply_right]
  have hCoordZero3 : ∀ a i, coordMaps i (lambdaBasis a : Fin n → ℚ) = 0 := by
    intro a i
    simp [coordMaps, Q, Submodule.projectionOnto_apply_right]
  have hCoordDelta : ∀ a i, coordMaps i (complementBasis a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [coordMaps, Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have hLatticeZero : ∀ i, ∀ v ∈ Λ, coordMaps i v = 0 := by
    intro i v hWitness
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr hWitness
    simp [coordMaps, this]
  have hBasisDecomp : ∀ x : Fin n → ℚ, x = ∑ i, lambdaCoord i x • (lambdaBasis i : Fin n → ℚ) + ∑ i, coordMaps i x • (complementBasis i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, lambdaCoord i x • (lambdaBasis i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (lambdaBasis.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, coordMaps i x • (complementBasis i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (complementBasis.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (lambdaBasis i : Fin n → ℚ),
    fun i => (complementBasis i : Fin n → ℚ), fun j i => lambdaCoord i (Pi.single j 1), fun j i => coordMaps i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact lambdaBasis.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (lambdaBasis i).2
    · intro v hWitness
      have := lambdaBasis.sum_repr ⟨v, hWitness⟩
      have h2 : v = ∑ i, lambdaBasis.repr ⟨v, hWitness⟩ i • (lambdaBasis i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact hBasisDecomp _
  · intro j
    constructor
    · intro h
      funext i
      exact hLatticeZero i _ h
    · intro h
      rw [hBasisDecomp (Pi.single j 1)]
      have h0 : ∀ i, coordMaps i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (lambdaBasis i).2
  · intro x hx
    funext a
    have := hLatticeZero a _ hx
    rw [map_sum] at this
    simpa [map_smul, hCoordDelta] using this
  · intro u tauLift hIndexMem2 heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have hCoordPairSpec2 : ∀ a (tauLift : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((lambdaBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + tauLift.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * tauLift.2 i) = u a + tauLift.1 a := by
      intro a tauLift
      refine dual_pairing_coords _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + tauLift.1 i) tauLift.2
      · rw [sum_mul_apply_single_eq, hLμ]
      · rw [sum_mul_apply_single_eq, hCoordZero3]
    have hCoordPairSpec : ∀ a (tauLift : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((complementBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + tauLift.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * tauLift.2 i) = tauLift.2 a := by
      intro a tauLift
      simp_rw [add_comm (∑ i, ((lambdaCoord i (Pi.single _ 1) : ℚ) : ℂ) * (u i + tauLift.1 i))]
      refine dual_pairing_coords _ _ _ a (fun i => ?_) (fun i => ?_) tauLift.2 (fun i => u i + tauLift.1 i)
      · rw [sum_mul_apply_single_eq, hCoordDelta]
      · rw [sum_mul_apply_single_eq, hShareZero]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := hCoordPairSpec2 a tauLift
      rw [show (∑ j, (((lambdaBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + tauLift.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * tauLift.2 i)) =
          ∑ j, (((lambdaBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + hIndexMem2.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * hIndexMem2.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], hCoordPairSpec2 a hIndexMem2] at this
      exact (add_left_cancel this).symm
    · have := hCoordPairSpec a tauLift
      rw [show (∑ j, (((complementBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + tauLift.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * tauLift.2 i)) =
          ∑ j, (((complementBasis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((lambdaCoord i (Pi.single j 1) : ℚ) : ℂ) * (u i + hIndexMem2.1 i) +
          ∑ i, ((coordMaps i (Pi.single j 1) : ℚ) : ℂ) * hIndexMem2.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], hCoordPairSpec a hIndexMem2] at this
      exact this.symm


theorem exists_basis_subset {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra homogeneous_eq_span_variable_pow
    have hInsertLinearIndep : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, homogeneous_eq_span_variable_pow⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInsertLinearIndep⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem abs_adjugate_le2 {ℓ : ℕ} (intMatrix : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |intMatrix k l| ≤ X) (i j : Fin ℓ) : |intMatrix.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := intMatrix.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem norm_mulVec_le {ℓ : ℕ} (gridWidth : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖gridWidth i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec gridWidth y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, gridWidth i j * y j‖ ≤ ∑ j, ‖gridWidth i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem norm_le_of_int_matrix_mulVec {ℓ : ℕ} (intMatrix : Matrix (Fin ℓ) (Fin ℓ) ℤ) (hDetNeZero17 : intMatrix.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |intMatrix k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (intMatrix.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (intMatrix.map (Int.cast : ℤ → ℂ)).adjugate = intMatrix.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate intMatrix).symm
  have hDetCastComplex : (intMatrix.map (Int.cast : ℤ → ℂ)).det = (intMatrix.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det intMatrix).symm
  have key : (intMatrix.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (intMatrix.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (intMatrix.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(intMatrix.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, hDetCastComplex]
    have : (1 : ℝ) ≤ ‖(intMatrix.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hDetNeZero17
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (norm_mulVec_le _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := abs_adjugate_le2 intMatrix X hX1 hX i j
  have h2 : ((|intMatrix.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem norm_le_of_rat_rows_mulVec (ℓ d0 : ℕ) (hOneLeD15 : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (entryBound3 : ℝ) (hOneLeBound6 : 1 ≤ entryBound3)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ entryBound3) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * entryBound3) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let intMatrix : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have hCastEqScaledA : intMatrix.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [intMatrix, ← hz k l]
  have hDetANeZero : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have hDetNeZero17 : intMatrix.det ≠ 0 := by
    intro h0
    have h1 : ((intMatrix.det : ℤ) : ℚ) = (intMatrix.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det intMatrix
    rw [hCastEqScaledA, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) hDetANeZero h1.symm
  have hD0Def : (1 : ℝ) ≤ d0 := by exact_mod_cast hOneLeD15
  set X : ℤ := max ⌈(d0 : ℝ) * entryBound3⌉ 1 with hLiftEq
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |intMatrix k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * entryBound3 := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * entryBound3⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * entryBound3))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have hXUpperBound : (X : ℝ) ≤ 2 * d0 * entryBound3 := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * entryBound3⌉ : ℤ) : ℝ) 1 := by
      rw [hLiftEq]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * entryBound3)
    have h3 : (1 : ℝ) ≤ d0 * entryBound3 := by nlinarith
    apply max_le <;> nlinarith
  have hCastMulVecE : Matrix.mulVec (intMatrix.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [intMatrix, Matrix.of_apply]
    rw [← this]
    ring
  have h := norm_le_of_int_matrix_mulVec intMatrix hDetNeZero17 X hX1 hX E
  rw [hCastMulVecE, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have hCastXNonneg : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * entryBound3) ^ ℓ := pow_le_pow_left₀ hCastXNonneg hXUpperBound ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * entryBound3) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * entryBound3) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem selectIndependentRows_holds : ModularFiniteness.GL.selectIndependentRows := by
  intro n ℓ T hT ε d0 hOneLeD15 hint C hC
  classical
  choose finite_coord_valuations_below_one hzf using hint
  have hEventuallyExistsIndepSet : ∀ᶠ m in PointCountHypotheses, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => exists_basis_subset (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp hEventuallyExistsIndepSet
  let indexOfFin : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range indexOfFin = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [indexOfFin]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (indexOfFin k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have hSpanEq : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (indexOfFin k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (indexOfFin k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [hSpanEq, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, indexOfFin, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm hNonzero28 hTGe E
    have hOneLeT19 : 1 ≤ T m := hT.2 m
    have hOneLeBound6 : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (indexOfFin k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (hNonzero28 (indexOfFin k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (indexOfFin k) l) k l = finite_coord_valuations_below_one m (indexOfFin k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (indexOfFin k) l
    have h := norm_le_of_rat_rows_mulVec I.card d0 hOneLeD15 (Matrix.of fun k l => ε m (indexOfFin k) l) (hli m hm.1)
      (fun k l => finite_coord_valuations_below_one m (indexOfFin k) l) hz (max C 1 * T m) hOneLeBound6 hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (indexOfFin k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem norm_sub_le_of_same_grid_cell {leftPoint rightPoint2 c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(leftPoint - c).re / s⌋ = ⌊(rightPoint2 - c).re / s⌋) (h2 : ⌊(leftPoint - c).im / s⌋ = ⌊(rightPoint2 - c).im / s⌋) :
    ‖leftPoint - rightPoint2‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (leftPoint - c).re - (rightPoint2 - c).re = (leftPoint - rightPoint2).re := by simp
  have e2 : (leftPoint - c).im - (rightPoint2 - c).im = (leftPoint - rightPoint2).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖leftPoint - rightPoint2‖ ≤ |(leftPoint - rightPoint2).re| + |(leftPoint - rightPoint2).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem floor_mem_Icc_of_abs_le2 {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem card_box_pow (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem concentrateNearBasePoint_holds : ModularFiniteness.GL.concentrateNearBasePoint := by
  intro hPrimeChar hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, hEtaSpec⟩ := hS
  have hCastKAddOnePos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with hEtaPrimeDef
  have hEtaScaledPos : 0 < η' := by positivity
  have hHalfEtaEq : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [hEtaPrimeDef]
    push_cast
    field_simp
    ring
  have hOneLeT19 : ∀ m, 1 ≤ T m := hT.2
  have hTNonneg : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (hOneLeT19 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (hOneLeT19 m) hEtaScaledPos.le
  have hRpowMulNat : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (hTNonneg m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' hEtaScaledPos
  set Cb : ℝ := 1 + ∑ i, |C i| with hC2
  have hOneLeCb : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have hCLeCb : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let eq_zero_of_trace_commute : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have hEventuallyDeviationBound : ∀ᶠ m in PointCountHypotheses, ∀ i, ∀ x ∈ S m, ‖φ i m x - eq_zero_of_trace_commute i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [eq_zero_of_trace_commute, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (hCLeCb i) (Real.rpow_nonneg (hTNonneg m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let gridWidth : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - eq_zero_of_trace_commute i m).re / s m⌋, ⌊(φ i m x - eq_zero_of_trace_commute i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-gridWidth m) (gridWidth m) ×ˢ Finset.Icc (-gridWidth m) (gridWidth m)
  let cellCover : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in PointCountHypotheses, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop hEtaScaledPos).comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in PointCountHypotheses, ((cellCover m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ cellCover m, x ∈ B := by
    filter_upwards [hEventuallyDeviationBound, hK] with m hm hKRelation
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((cellCover m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hScaledRadiusNonneg : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have hBoxRadiusNonneg : 0 ≤ gridWidth m := by
        have := Int.ceil_nonneg hScaledRadiusNonneg
        simp only [gridWidth]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (gridWidth m : ℝ) + 1) ^ 2) ^ k := card_box_pow k (gridWidth m) hBoxRadiusNonneg
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 :=   by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (gridWidth m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [gridWidth]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (gridWidth m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ gridWidth m := by exact_mod_cast hBoxRadiusNonneg
        linarith
      have h3 : ((2 * (gridWidth m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [hHalfEtaEq, hRpowMulNat]
      calc ((cellCover m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 *    Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu     (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have hAbsScaledReLe : |(φ i m x - eq_zero_of_trace_commute i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have hAbsScaledImLe : |(φ i m x - eq_zero_of_trace_commute i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨floor_mem_Icc_of_abs_le2 hAbsScaledReLe, floor_mem_Icc_of_abs_le2 hAbsScaledImLe⟩
  obtain ⟨S', hsub, hSubsetSize, hB⟩ := hpc α T hT.1 S η hη hEtaSpec cellCover hcov
  have hAlphaNonempty : Nonempty α := by
    obtain ⟨m, hm⟩ := hEtaSpec.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hOneLeT19 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in PointCountHypotheses, x0 m ∈ S' m := by
    obtain ⟨chosenSubset, _, hS'⟩ := hSubsetSize
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ chosenSubset := Real.rpow_pos_of_pos (by linarith [hOneLeT19 m]) chosenSubset
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, hSubsetSize, hEtaScaledPos, hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m hBoundEv hX0Mem2 x hx
  obtain ⟨B, hBMemCover, hSubsetB⟩ := hBoundEv
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hBMemCover
  have c1 := (Finset.mem_filter.mp (hSubsetB hx)).2
  have c2 := (Finset.mem_filter.mp (hSubsetB hX0Mem2)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := norm_sub_le_of_same_grid_cell (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (hTNonneg m)]
        ring

end

end ModularFiniteness.GL.LinearAlgebraToolkit
