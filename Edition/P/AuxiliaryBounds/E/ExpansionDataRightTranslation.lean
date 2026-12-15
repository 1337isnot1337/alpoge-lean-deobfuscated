/- Reading edition
Translates expansion matrices by a determinant-one integral matrix, preserving first-row
independence, total radius, and filtration values while transporting adaptedness and the
generic fiber.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace AdaptedSectionFiniteness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem det_toF_eq_cast (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem independent_rows_mul_det_one {a0 a1 base_specialization b1 topLeft topRight bottomLeft bottomRight : L} (hc : topLeft * bottomRight - topRight * bottomLeft = 1)
    (hab : a0 * b1 ≠ a1 * base_specialization) :
    (a0 * topLeft + a1 * bottomLeft) * (base_specialization * topRight + b1 * bottomRight) ≠ (a0 * topRight + a1 * bottomRight) * (base_specialization * topLeft + b1 * bottomLeft) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * base_specialization - a0 * b1) * hc

def move {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (hOneLeHPrime3 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H') : h.ExpansionData k where
  g v := toF (E.mappedLift v * γ)
  det v := by
    rw [det_toF_eq_cast, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  pairwise_first_rows_independent := by
    intro v w hvw
    have h1 := E.pairwise_first_rows_independent hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [det_toF_eq_cast, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact independent_rows_mul_det_one hc h1
  z := E.z
  R := E.R
  int := E.int
  mappedLift v := E.mappedLift v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := hOneLeHPrime3
  bound := hb

variable {h}

theorem move_totalRadius {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hOneLeHPrime3 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hOneLeHPrime3 hb).degree2 = E.degree2 := rfl

theorem move_z {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hOneLeHPrime3 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hOneLeHPrime3 hb).z = E.z := rfl

theorem move_height_eq2 {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hOneLeHPrime3 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hOneLeHPrime3 hb).H = H' := rfl

theorem isAdapted_move_zero_one2 {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hOneLeHPrime3 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.IsAdapted (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' hOneLeHPrime3 hb).IsAdapted (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [LocalModels.Data2.ratio_scalar_descends, E.cast] at h2
  simp only [LocalModels.Data2.ratio_scalar_descends, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem move_genericFiber_eq {k : ℕ} (E : h.ExpansionData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hOneLeHPrime3 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.IsAdapted (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' hOneLeHPrime3 hb).eval2 (0, 1) = E.eval2 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := isAdapted_move_zero_one2 E γ hγ H' hOneLeHPrime3 hb hp
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff, ← LocalModels.Data2.supportFiltration_eval_of_adapted _ hp]
  have hDetNeZero : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [det_toF_eq_cast, hγ]; exact one_ne_zero
  rw [LocalModels.support_genericFiber_changeCoordinates E.toData2 (move h E γ hγ H' hOneLeHPrime3 hb).toData2 (toF γ) hDetNeZero
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end AdaptedSectionFiniteness
end ZeroEstimates.Field
