/- Reading edition
Proves that only finitely many integral symplectic matrices send some c-reduced point to
another c-reduced point, by bounding matrix entries via reduced metric estimates and trace
bounds.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.D.DominanceClosurePropertiesOfForms
import P.Siegel.R.ReducedMetricComplexStructureBounds
import P.Siegel.T.TraceBoundForIntegerMatrixFamilies
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix

variable {g : ℕ}

private lemma intMatrixToReal_mul2 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    intMatrixToReal2 (A * B) = intMatrixToReal2 A * intMatrixToReal2 B := by
  unfold intMatrixToReal2
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma intMatrixToReal_one {κ : Type} [DecidableEq κ] : intMatrixToReal2 (1 : Matrix κ κ ℤ) = 1 := by
  unfold intMatrixToReal2
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma intMatrixToReal_transpose_mul_J_mul (γ : SubFamily g) :
    (intMatrixToReal2 γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal2 γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : MatrixFamily g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [intMatrixToReal2] using h

private lemma toR_intToRat_eq_intMatrixToReal (A : MatrixFamily g ℤ) : toR (intToRat A) = intMatrixToReal2 A := by
  ext i j
  simp [toR, intToRat, intMatrixToReal2]

theorem siegel_set_finite : FinitenessStatement := by
  intro g c hc
  obtain ⟨c', hc', hCComparison⟩ := reduced_metric_and_complex_structure_bounds g c hc
  obtain ⟨C, hC⟩ := integer_entries_bounded_by_trace (SymplecticIndex g ⊕ SymplecticIndex g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : SubFamily g | ∃ τ, IsReduced3 c τ ∧ IsReduced3 c (act2 γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, hGammaAtTau⟩ i j
    obtain ⟨hW, -⟩ := hCComparison τ hτ
    obtain ⟨hW', -⟩ := hCComparison _ hGammaAtTau
    have hP := ((dominance_closure_properties _ _ c' (extendModuli τ) _ hc' hW).2 (extendModuli (act2 γ.1 τ)) _ hW').2
    set G := intMatrixToReal2 γ.1 with hG
    set H := intMatrixToReal2 (γ⁻¹).1 with hH
    set K := hcLe2 τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← intMatrixToReal_mul2, ← intMatrixToReal_one]
      exact congrArg (fun γ : SubFamily g => intMatrixToReal2 γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← intMatrixToReal_mul2, ← intMatrixToReal_one]
      exact congrArg (fun γ : SubFamily g => intMatrixToReal2 γ.1) (inv_mul_cancel γ)
    obtain ⟨baseData9, hBaseSpec6, -, hFinalSpec⟩ := gram_bounds g
    have hcx : hcLe2 (act2 γ.1 τ) = G * K * H := by
      rw [baseData9, (hFinalSpec _ (hBaseSpec6 γ).1).2 τ hτ.1 |>.2.1, toR_intToRat_eq_intMatrixToReal, inv_eq_right_inv hGH]
    have hS := intMatrixToReal_transpose_mul_J_mul γ
    rw [← hG] at hS
    have hTransposeHJ : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * extendModuli (act2 γ.1 τ) = extendModuli τ * H := by
      simp only [extendModuli, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * extendModuli τ = extendModuli (act2 γ.1 τ) * G := by
      simp only [extendModuli, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [hTransposeHJ, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (SymplecticIndex g ⊕ SymplecticIndex g) (SymplecticIndex g ⊕ SymplecticIndex g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (extendModuli τ) 0 0 (extendModuli (act2 γ.1 τ)) with hPEq
    have hR : intMatrixToReal2 A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, intMatrixToReal2, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (intMatrixToReal2 A)ᵀ * P = P * intMatrixToReal2 A := by
      rw [hR, hPEq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have hMatrixSqOne : intMatrixToReal2 A * intMatrixToReal2 A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨hBlockIdentity, -⟩ := complex_structure_properties g
    have hDetPUnit : IsUnit P.det := by
      rw [hPEq, det_fromBlocks_zero₂₁, (hBlockIdentity τ hτ.1).2.2.2.1, (hBlockIdentity _ hGammaAtTau.1).2.2.2.1, mul_one]
      exact isUnit_one
    have hTraceLe : ((intMatrixToReal2 A)ᵀ * P * intMatrixToReal2 A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, hMatrixSqOne, Matrix.mul_one, mul_nonsing_inv P hDetPUnit, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have hConjugateMemSpan : P⁻¹ * (intMatrixToReal2 A)ᵀ * P ∈ Submodule.span ℝ (intMatrixToReal2 '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P hDetPUnit, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact hTraceLe) A rfl hConjugateMemSpan (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (SymplecticIndex g)).pi fun _ =>
      (Set.univ : Set (SymplecticIndex g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : SubFamily g => (γ.1 : SymplecticIndex g → SymplecticIndex g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end Siegel2
