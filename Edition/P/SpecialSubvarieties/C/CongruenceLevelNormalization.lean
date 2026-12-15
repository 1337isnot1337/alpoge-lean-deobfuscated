/- Reading edition
Proves integral matrix trace compatibility and that congruence to the identity modulo M is
preserved under conjugation and inversion, then assembles a level normalization statement
from several auxiliary inputs.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements
import P.Siegel.T.ThetaPairConsistencyRelations

set_option autoImplicit false
noncomputable section
namespace Siegel4.LevelCongruenceNormalizes
open Matrix Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma exists_int_multiple2 (f : MatrixFamily g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : MatrixFamily g ℤ, intToRat z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : SymplecticIndex g × SymplecticIndex g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [intToRat] using hz (i, j)
lemma castMatrix_mul5 (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma trace_intCast (A : MatrixFamily g ℤ) : (intToRat A).trace = (A.trace : ℤ) := by simp [intToRat, trace]
lemma sector_and_auxiliary_inputs (exists_singleton_norm_lower_bound : hCoordBounds) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : MatrixFamily g ℤ, CongruentMod M ε 1 → CongruentMod M ε' 1 →
    (∀ A ∈ 𝔥, intToRat ε * A * intToRat ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, hANotMem⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((exists_singleton_norm_lower_bound g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact hANotMem ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := exists_int_multiple2 A
  obtain ⟨b, hbSpec, B', eB⟩ := exists_int_multiple2 B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← trace_intCast, castMatrix_mul5, castMatrix_mul5, castMatrix_mul5, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h1
  obtain ⟨C', hC'⟩ := ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := trace_intCast (B' * A')
  rw [t, castMatrix_mul5, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, hbSpec] using this
lemma castMatrix_inv_mul4 (γ : SubFamily g) : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := by
  rw [← castMatrix_mul5, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma isNearInteger_conj {M : ℕ} (γ : SubFamily g) {δ : SubFamily g} (h : CongruentMod M δ.1 1) : CongruentMod M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h
  refine ValuationGaloisDescent.matrix_congr_iff_exists_smul.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma isNearInteger_inv {M : ℕ} {δ : SubFamily g} (h : CongruentMod M δ.1 1) : CongruentMod M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h
  refine ValuationGaloisDescent.matrix_congr_iff_exists_smul.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem combined_estimates (red : AdaptedPolynomialBasis) (fin : FiniteCompatibleSubspacesAtLevel) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) : Siegel4.LevelCongruenceNormalizes := by
  intro g 𝔥 τ₀ adm
  obtain ⟨hSubalg, -, -, dom, -⟩ := (hBlock5 g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (overflow_le_bucket_capacity g 𝔥 τ₀ hSubalg).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => sector_and_auxiliary_inputs exists_singleton_norm_lower_bound p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, hReduce⟩ := routing_lower_bound g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : SubFamily g), ∀ σ ∈ domain2 𝔥, IsReduced3 c (act2 α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ intToRat α.1 * X * intToRat α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := map_arithmeticAction2 g _ (a2 α).1
    obtain ⟨𝔨, hKSpec⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ hKSpec
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((hBlock5 g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (castMatrix_inv_mul4 α)]; exact hKSpec
  obtain ⟨𝔨, hKAdjoint, hKBound⟩ := k γ _ hτ' hγ
  obtain ⟨kProd, hReducedMem, hReducedEq⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, castMatrix_mul5, ((hReduce _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have hEntryDvd : CongruentMod (M (kProd, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨hReducedMem, hKAdjoint⟩))) (hδ i j)
  have hMulHom : ∀ α β : SubFamily g, intToRat (α * β).1 = intToRat α.1 * intToRat β.1 := fun α β => castMatrix_mul5 _ _
  have le := hM (kProd, 𝔨) _ _ (isNearInteger_conj γ (isNearInteger_inv hEntryDvd)) (isNearInteger_conj γ hEntryDvd) fun X hX => by
    have i := castMatrix_inv_mul4 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (hKBound _).1 ((hReducedEq (intToRat (γ * δ)⁻¹.1 * X * intToRat (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, hMulHom, mul_assoc] using this
  refine ⟨intToRat δ.1 * A * intToRat δ⁻¹.1, (hKBound _).2 (by
    simpa only [_root_.mul_inv_rev, hMulHom, mul_assoc] using le ((hReducedEq A).1 hA)), ?_⟩
  have : graphPoint δ = (intToRat δ.1).map (Rat.castHom ℝ) := by ext i j; simp [graphPoint, intToRat]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, castMatrix_inv_mul4, mul_one]

end Siegel4.LevelCongruenceNormalizes
