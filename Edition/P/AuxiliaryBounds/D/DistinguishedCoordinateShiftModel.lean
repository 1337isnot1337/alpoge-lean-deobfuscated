/- Reading edition
Shows that shifting the distinguished coordinate of a signed digit family yields the same
model as the corresponding row shear, for general exponents and for the scale exponent.
-/

module
public import P.AuxiliaryBounds.D.DistinguishedCoordinateTransvections
public import P.AuxiliaryBounds.D.DisjointRowShearInvariance
public import P.AuxiliaryBounds.R.RowShearBoundsAndConeSums
public import P.AuxiliaryBounds.S.ShearInterpolationIndependentExtension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)

open Classical in
theorem shift_coord_model_eq_row_shear (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, IsDecreasingProfile n (frame4.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.toBase5.coneSum2 P n frame4.b (shiftDistinguishedCoordinate frame4 E s) =
      w.toBase5.coneSum2 P n frame4.b (rowShear2 E (none, frame4.τ) (some (.inr frame4.j), frame4.τ) s) := by
  rw [Setup2.coneSum_eq_shiftIncrement _ P hP, Setup2.coneSum_eq_shiftIncrement _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr frame4.j), i.2) o else E i o
  have hNoneNeSomeInr : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr frame4.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {frame4.τ} = rowShear2 E (none, frame4.τ) (some (.inr frame4.j), frame4.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = frame4.τ
      · subst h; simp [H, rowShear2]
      · simp [H, rowShear2, Function.update_apply, h]
    · simp [H, rowShear2, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ frame4.τ →
      H (insert frame4.τ (insert a T)) = rowShear2 (H (insert frame4.τ T)) (none, a) (some (.inr frame4.j), a) s := by
    intro T a hA hANeTau
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, rowShear2, hA, hANeTau]
      · simp [H, rowShear2, Function.update_apply, h]
    · simp [H, rowShear2, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), frame4.τ ∉ T →
      (Uniform2 fun o i => H (insert frame4.τ T) i o) ∧
        Cone.coneSum2 (w.toBase5.sys P hP) n frame4.b (fun o i => H (insert frame4.τ T) i o) =
          Cone.coneSum2 (w.toBase5.sys P hP) n frame4.b (fun o i => H {frame4.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact ZeroEstimates.ShearInterpolation.nondegenerate_update_unimodular hE (hNoneNeSomeInr frame4.τ) s
    | @insert a T hA ih =>
      intro hτ
      have hANeTau : a ≠ frame4.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a hA hANeTau]
      refine ⟨ZeroEstimates.ShearInterpolation.nondegenerate_update_unimodular ih'.1 (hNoneNeSomeInr a) s, ?_⟩
      rw [← ih'.2]
      have hForAllMeasures : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ),
          frame4.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ frame4.b (some (.inr frame4.j), a) m μ := by
        intro m μ _
        simp [ProfilePerturbationData.b, frame4.eq a hANeTau]
      have hConeStep := Cone.cone_update_eq2 (w.toBase5.sys P hP) hb (hNoneNeSomeInr a) (0 : Fin 2) hForAllMeasures 1 s ih'.1
      rw [← hConeStep]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [rowShear2]
      · simp [rowShear2, Function.update_apply, hi]
  have hEqHInsertErase : shiftDistinguishedCoordinate frame4 E s = H (insert frame4.τ (Finset.univ.erase frame4.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, shiftDistinguishedCoordinate]
    · simp [H, shiftDistinguishedCoordinate]
  rw [hEqHInsertErase, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem shift_coord_model_eq_row_shear_scale (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.toBase5.coneSum2 P sc.n frame4.b (shiftDistinguishedCoordinate frame4 E s) =
      w.toBase5.coneSum2 P sc.n frame4.b (rowShear2 E (none, frame4.τ) (some (.inr frame4.j), frame4.τ) s) := by
  have hb : ∀ i, IsDecreasingProfile sc.n (frame4.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := frame4.toBoundedStep i
    refine ⟨fun m => ?_, ⟨frame4.betaScale2.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [ProfilePerturbationData.b, hz m hm']
  exact shift_coord_model_eq_row_shear frame4 P hP sc.n hb E hE s

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
