/- Reading edition
Characterizes a nondegenerate special Lie subalgebra as the rational eigenvectors of an
integral projection tensor, then deduces finiteness of special subalgebras of fixed level
meeting the c-reduced region from bounded tensor coefficients.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.I.InverseQuadraticFormCoercivity
import P.Siegel.D.DominanceClosurePropertiesOfForms
import P.Siegel.R.ReducedMetricComplexStructureBounds
import P.Siegel.T.TraceBoundForIntegerMatrixFamilies
import P.Siegel.P.ProjectionBoundFromMatrixEstimates

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma eq_zero_of_trace_orthogonal3 (estimates4 : hCoordBounds) (polyBounds : SpecialLieStructure) {𝔩 : Lie g} {τ : CoordinateFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ) {W : MatrixFamily g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ project2 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have hTraceZero : ∀ Z ∈ project2 𝔩, (toR W * Z).trace = 0 := by
    intro Z hZ2
    have hZ' : Z ∈ realSpan2 {A : MatrixFamily g ℚ | ∀ B ∈ ({W} : Set (MatrixFamily g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) hZ2
    exact ((estimates4 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (polyBounds g 𝔩 τ hN).2.1 _ hR hTraceZero
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma exists_int_multiple3 (X : MatrixFamily g ℚ) : ∃ (B : MatrixFamily g ℤ) (k : ℤ), k ≠ 0 ∧ intToRat B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (SymplecticIndex g × SymplecticIndex g)) (fun p => X p.1 p.2)
  choose z hz using fun p : SymplecticIndex g × SymplecticIndex g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [intToRat, this, zsmul_eq_mul]

private def eigenLatticeSet (N : ℕ) (v : TensorMatrix g ℤ) : Set (MatrixFamily g ℚ) :=
  {X | ∃ (B : MatrixFamily g ℤ) (k : ℤ), k ≠ 0 ∧ intToRat B = (k : ℚ) • X ∧ (N : ℚ) • intToRat B = intToRat (map_mem2 v B)}

private lemma mem_iff_mem_eigenLatticeSet (estimates4 : hCoordBounds) (polyBounds : SpecialLieStructure) {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ)
    {N : ℕ} (hNPos7 : 0 < N) {v : TensorMatrix g ℤ}
    (hWitness : ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0) (X : MatrixFamily g ℚ) :
    X ∈ 𝔩 ↔ X ∈ eigenLatticeSet N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := exists_int_multiple3 X
    refine ⟨B, k, hk, hB, ?_⟩
    have hMem : intToRat B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • intToRat B - intToRat (map_mem2 v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ hMem) (hWitness B).1
    exact sub_eq_zero.mp (eq_zero_of_trace_orthogonal3 estimates4 polyBounds hN hW (hWitness B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (hWitness B).1
    have hNeZero : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast hNPos7.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hNeZero, one_smul] at h

private lemma finite_of_bounded_entries (K : ℝ) : {v : TensorMatrix g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v hWitness
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((hWitness p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((hWitness p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma finite_subalgebras_of_level (estimates4 : hCoordBounds) (polyBounds : SpecialLieStructure) (hS : QuadraticProjectionBound) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N ∧ ∃ τ, IsReduced3 c τ ∧ TorsionMatrixCompatibility 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((finite_of_bounded_entries (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, TorsionMatrixCompatibility 𝔩 τ ∧ ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨hNPos7, τ, hN, hWitness⟩ hOther ⟨-, τ', hN', hv'⟩
    ext X
    rw [mem_iff_mem_eigenLatticeSet estimates4 polyBounds hN hNPos7 hWitness, mem_iff_mem_eigenLatticeSet estimates4 polyBounds hN' hNPos7 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, hWitness⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, hWitness⟩

theorem finite_special_subalgebras_bounded_level : FiniteCompatibleSubspacesAtLevel := by
  intro g c N hc
  exact finite_subalgebras_of_level estimates3 projection_structure_bounds (projection_bound_from_matrix_estimates complex_structure_properties estimates3 projection_structure_bounds inverse_weighted_coercivity dominance_closure_properties reduced_metric_and_complex_structure_bounds integer_entries_bounded_by_trace) g c N hc

end Siegel2
