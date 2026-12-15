/- Reading edition
Defines three unipotent integer shear matrices over the ring of integers, proving
determinant one, pairwise nondegeneracy, house bounds by 3 for their entries, and a
uniform house bound over Galois conjugates.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ShearChartMatrices

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def chartMatrix (v : Fin 3) : Matrix (Fin 2) (Fin 2) (𝓞 L) :=
  !![((1 : ℤ) : 𝓞 L), ((-((v.val + 1 : ℕ) : ℤ) : ℤ) : 𝓞 L); ((0 : ℤ) : 𝓞 L), ((1 : ℤ) : 𝓞 L)]

theorem det_chart_matrix (v : Fin 3) : (chartMatrix (L := L) v).det = 1 := by
  simp [chartMatrix, Matrix.det_fin_two_of]

theorem intCast_ringOfIntegers_injective {m m' : ℤ} (hmm : ((m : 𝓞 L)) = ((m' : 𝓞 L))) : m = m' := by
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) hmm
  simp only [map_intCast] at h2
  exact_mod_cast h2

theorem chartMatrix_pairwise_cross_ne_zero : Pairwise fun v v' : Fin 3 =>
    chartMatrix (L := L) v 0 0 * chartMatrix v' 0 1 - chartMatrix v 0 1 * chartMatrix v' 0 0 ≠ 0 := by
  intro v v' hvv' heq
  apply hvv'
  have h1 : (((v.val : ℤ) - v'.val : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by
    simp only [chartMatrix] at heq
    simp at heq
    push_cast
    linear_combination heq
  have h2 := intCast_ringOfIntegers_injective h1
  exact Fin.ext (by omega)

theorem chartMatrix_entry_eq_small_int (v : Fin 3) (i j : Fin 2) : ∃ m : ℤ, |m| ≤ 3 ∧ chartMatrix (L := L) v i j = (m : 𝓞 L) := by
  have hWitness := v.isLt
  fin_cases i <;> fin_cases j
  · exact ⟨1, by norm_num, by simp [chartMatrix]⟩
  · exact ⟨-((v.val + 1 : ℕ) : ℤ), abs_le.2 ⟨by omega, by omega⟩, by simp [chartMatrix]⟩
  · exact ⟨0, by norm_num, by simp [chartMatrix]⟩
  · exact ⟨1, by norm_num, by simp [chartMatrix]⟩

theorem house_chartMatrix_entry_le_three (v : Fin 3) (i j : Fin 2) :
    NumberField.house (((chartMatrix (L := L) v i j : 𝓞 L)) : L) ≤ ((3 : ℕ) : ℝ) := by
  obtain ⟨m, hm, he⟩ := chartMatrix_entry_eq_small_int (L := L) v i j
  have e1 : (((m : 𝓞 L)) : L) = (m : L) := by simp
  rw [he, e1, NumberField.house_intCast]
  have h3 : ((|m| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast at h3 ⊢
  linarith

theorem chartMatrix_affine_ne_zero {x : 𝓞 L} (hx : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → x ≠ (v : 𝓞 L)) (v : Fin 3) :
    chartMatrix v 0 0 * x + chartMatrix v 0 1 ≠ 0 := by
  intro heq
  have hWitness := v.isLt
  apply hx ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega)
  simp only [chartMatrix] at heq
  simp at heq
  push_cast at heq ⊢
  linear_combination heq

theorem exists_galois_house_bound (ϖ : 𝓞 L) :
    ∃ multiplier3 : ℕ, ∀ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L) ≤ multiplier3 := by
  refine ⟨⌈∑ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L)⌉₊, fun τ => ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun τ : L ≃ₐ[ℚ] L => NumberField.house (((τ • ϖ : 𝓞 L)) : L))
    (fun τ _ => NumberField.house_nonneg _) (Finset.mem_univ τ)

theorem nodeIndex_cast_injective {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 3 < p) :
    Function.Injective fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : K) : OnePoint K) := by
  intro v v' hImageEq
  have h1 : (((v.val + 1 : ℕ) : ℤ) : K) = (((v'.val + 1 : ℕ) : ℤ) : K) :=
    OnePoint.coe_injective hImageEq
  simp only [Int.cast_natCast] at h1
  have h2 := (CharP.natCast_eq_natCast K p).1 h1
  have hWitness := v.isLt
  have hv' := v'.isLt
  have h3 : v.val + 1 = v'.val + 1 := by
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext (by omega)

end ZetaTheory.GridApproximation.ShearChartMatrices
