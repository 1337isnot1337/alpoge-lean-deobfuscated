/- Reading edition
Proves that linear independence matches a nonzero maximal minor, the weighted maximal
minor scales by the determinant under left multiplication, bounds each minor, is attained
or zero, and is positive for positive weights.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

namespace MinorPropertiesProof

open Matrix Module

variable {k J : Type} [Field k] {r : ℕ}

theorem exists_det_ne_zero_of_linear_independent [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) :
    ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0 := by
  classical
  have hrk : A.rank = r := by
    simpa using LinearIndependent.rank_matrix (M := A) h
  have htop : Submodule.span k (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrk, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hSubset, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ k (Fin r → k) := Basis.mk hli (by rw [hSubset, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent k (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem linear_independent_of_det_ne_zero (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (h : (A.submatrix id σ).det ≠ 0) : LinearIndependent k A := by
  have hu : IsUnit (A.submatrix id σ) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
  have hRowsIndep : LinearIndependent k (A.submatrix id σ).row := linearIndependent_rows_iff_isUnit.mpr hu
  exact LinearIndependent.of_comp (LinearMap.funLeft k k σ) hRowsIndep

variable (v : AbsoluteValue k ℝ) (ω : J → ℝ)

theorem weighted_minor_le_sup [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J) :
    v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ weightedMaxMinor v A ω :=
  le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    (Finite.bddAbove_range _) σ

theorem weightedMaxMinor_mul_left (g : Matrix (Fin r) (Fin r) k) (A : Matrix (Fin r) J k) :
    weightedMaxMinor v (g * A) ω = v g.det * weightedMaxMinor v A ω := by
  unfold weightedMaxMinor
  rw [Real.mul_iSup_of_nonneg (v.nonneg _)]
  congr 1
  ext σ
  have hs : (g * A).submatrix id σ = g * A.submatrix id σ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hs, det_mul, map_mul, mul_assoc]

theorem weightedMaxMinor_attained_or_zero [Fintype J] (A : Matrix (Fin r) J k) :
    (∃ σ : Fin r → J, weightedMaxMinor v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ weightedMaxMinor v A ω = 0 := by
  rcases isEmpty_or_nonempty (Fin r → J) with h | h
  · exact Or.inr (Real.iSup_of_isEmpty _)
  · obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    exact Or.inl ⟨σ, hσ.symm⟩

theorem one_le_distortionFactor (A : Matrix (Fin r) J k) : 1 ≤ distortionFactor v A ω :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)

theorem weightedMaxMinor_pos [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) (hω : ∀ j, 0 < ω j) :
    0 < weightedMaxMinor v A ω := by
  obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linear_independent A h
  exact (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => hω (σ j))).trans_le (weighted_minor_le_sup v ω A σ)

end MinorPropertiesProof

open MinorPropertiesProof in
theorem weighted_minor_facts : minorPropertiesStatement := fun _ _ _ _ _ A =>
  ⟨⟨exists_det_ne_zero_of_linear_independent A, fun ⟨σ, h⟩ => linear_independent_of_det_ne_zero A σ h⟩,
    fun v ω _ => ⟨fun g => weightedMaxMinor_mul_left v ω g A, weighted_minor_le_sup v ω A, one_le_distortionFactor v ω A, weightedMaxMinor_attained_or_zero v ω A,
      weightedMaxMinor_pos v ω A⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
