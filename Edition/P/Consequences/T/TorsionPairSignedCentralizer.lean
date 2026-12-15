/- Reading edition
Constructs a matrix with prescribed eigenvectors of eigenvalues 1 and −1 and places the
Galois action preserving two torsion lines in its signed centralizer.
-/

module
public import P.Consequences.T.ThetaOrbitCyclotomicAuxiliaryCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def rowDet (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem rowDet_specialLinear_invariant (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    rowDet (u ᵥ* g.1) (v ᵥ* g.1) = rowDet u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [rowDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem matrix_eq_of_two_row_actions [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : rowDet a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have ha1 := congrFun ha 1
  have hbZero16 := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 ha1 hbZero16 hb1
  simp only [rowDet] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * hbZero16
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * ha1 - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * hbZero16 - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * ha1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def torsionPairInvolution (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (rowDet a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem first_row_fixed_by_involution [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : rowDet a b ≠ 0) : a ᵥ* torsionPairInvolution a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [rowDet] at key
  ext i
  fin_cases i
  · simp [torsionPairInvolution, rowDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [torsionPairInvolution, rowDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem second_row_negated_by_involution [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : rowDet a b ≠ 0) : b ᵥ* torsionPairInvolution a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [rowDet] at key
  ext i
  fin_cases i
  · simp [torsionPairInvolution, rowDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [torsionPairInvolution, rowDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def signedCentralizer (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem signedCentralizer_operator_eq [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : tensorActionSum ρ (signedCentralizer J) φ = averageOverNormalizer ρ J φ := by
  unfold tensorActionSum averageOverNormalizer cartanNormalizer
  congr 1
  ext g
  simp [signedCentralizer]

section AuxiliaryLemmas20

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem exists_independent_torsion_coords {e : (Fin 2 → ZMod p) →+ GeometricPoints W}
    {T : Fin 2 → GeometricPoints W} (he : IsTorsionBasis W p e) (hT : IsGaloisStableTorsionLinePair W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ rowDet a b ≠ 0 := by
  obtain ⟨hSpanT, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← hSpanT i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have hNonzero : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← hSpanT i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact hNonzero 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact hNonzero 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hNonzero 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have hbZero16 : b 0 = 0 := by
          simp only [rowDet, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [hbZero16, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [rowDet] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem galois_mem_signedCentralizer {e : (Fin 2 → ZMod p) →+ GeometricPoints W}
    {T : Fin 2 → GeometricPoints W} (he : IsTorsionBasis W p e) (hT : IsGaloisStableTorsionLinePair W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : rowDet a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, galoisAction W σ (e v) = e (v ᵥ* g.1)) : g ∈ signedCentralizer (torsionPairInvolution a b) := by
  have hPreimageT : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := hPreimageT 0 a ha
  obtain ⟨j', z', hz'⟩ := hPreimageT 1 b hb
  have hMatrixEq := rowDet_specialLinear_invariant a b g
  have hFirstRowFixed := first_row_fixed_by_involution hd
  have hSecondRowNeg := second_row_negated_by_involution hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← hMatrixEq, hz, hz']
    simp only [rowDet, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply matrix_eq_of_two_row_actions hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hFirstRowFixed, hz, Matrix.smul_vecMul, hFirstRowFixed]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hSecondRowNeg, hz', Matrix.smul_vecMul, hSecondRowNeg,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply matrix_eq_of_two_row_actions hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, hSecondRowNeg, hFirstRowFixed, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, hFirstRowFixed, hSecondRowNeg, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← hMatrixEq, hz, hz']
    simp only [rowDet, Pi.smul_apply, smul_eq_mul]
    ring

end AuxiliaryLemmas20

private def doubleExponential2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem threshold_eq_doubleExp_160 : hugePrimeThreshold = doubleExponential2 160 := rfl

private theorem doubleExp_twenty_le (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ doubleExponential2 k := by
  unfold doubleExponential2
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem doubleExp_twenty_le_of_threshold (h : hugePrimeThreshold ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [threshold_eq_doubleExp_160] at h
  exact (doubleExp_twenty_le 160 (by norm_num)).trans h

open Classical in
public theorem torsion_pair_reduction_of_centralizer : ThetaRealizationAuxiliaryReduction := by
  intro hHyp5 hS F _ _ W p n s k _ κ ρ T hΔ hp hType hThreshold hWeil hT
  have hPLarge : 2 ^ 2 ^ 20 ≤ p := doubleExp_twenty_le_of_threshold hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hPGe20 : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans hPLarge
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, hConjHeight, hNonzero⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hRelation⟩ :=
    hHyp5 F W p n s k κ ρ ι τ μ hΔ hPGe20 hType hThreshold hWeil hConjHeight
  obtain ⟨a, b, ha, hb, ha0, hbZero16, hd⟩ := exists_independent_torsion_coords he hT
  have hsum : averageOverNormalizer ρ (torsionPairInvolution a b) (thetaComponent κ τ) ≠ 0 := by
    refine hNonzero (torsionPairInvolution a b) a b 1 one_ne_zero ha0 hbZero16 ?_ ?_ ?_ ?_
    · simpa using first_row_fixed_by_involution hd
    · simpa using second_row_negated_by_involution hd
    · rw [← ha]
      exact hRelation a ha0
    · rw [← hb]
      exact hRelation b hbZero16
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (signedCentralizer (torsionPairInvolution a b)) x hΔ hp hType hThreshold
    hWeil hConjHeight he hf hζ hσ (galois_mem_signedCentralizer he hT ha hb hd)
    (by rwa [signedCentralizer_operator_eq])

end ArithmeticResults
