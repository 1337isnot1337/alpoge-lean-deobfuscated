/- Reading edition
Shows that shifting the distinguished coordinates across conjugates produces the same
filtration as a single row shear under the stated profile and nondegeneracy assumptions.
-/

module
public import P.ZeroEstimates.D.DistinguishedCoordinateShift
public import P.ZeroEstimates.S.ShearInvarianceOfConeFiltrations
public import P.ZeroEstimates.M.ModularShearApproximationBounds
public import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)

open Classical in
theorem shift_coord_model_eq_row_shear (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, IsDecreasingProfile n (transfer16.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.toBase5.coneSum2 P n transfer16.b (shiftDistinguishedCoordinate transfer16 E s) =
      w.toBase5.coneSum2 P n transfer16.b (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) s) := by
  rw [Setup2.coneSum_eq_shiftIncrement _ P hP, Setup2.coneSum_eq_shiftIncrement _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr transfer16.j), i.2) o else E i o
  have hNoneNeSomeInr : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr transfer16.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {transfer16.τ} = rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = transfer16.τ
      · subst h; simp [H, rowShear2]
      · simp [H, rowShear2, Function.update_apply, h]
    · simp [H, rowShear2, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ transfer16.τ →
      H (insert transfer16.τ (insert a T)) = rowShear2 (H (insert transfer16.τ T)) (none, a) (some (.inr transfer16.j), a) s := by
    intro T a hA hANeTau
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, rowShear2, hA, hANeTau]
      · simp [H, rowShear2, Function.update_apply, h]
    · simp [H, rowShear2, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), transfer16.τ ∉ T →
      (Uniform2 fun o i => H (insert transfer16.τ T) i o) ∧
        Cone.coneSum2 (w.toBase5.sys P hP) n transfer16.b (fun o i => H (insert transfer16.τ T) i o) =
          Cone.coneSum2 (w.toBase5.sys P hP) n transfer16.b (fun o i => H {transfer16.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact ZeroEstimates.ConeBounds.nondegenerate_update_unimodular hE (hNoneNeSomeInr transfer16.τ) s
    | @insert a T hA ih =>
      intro hτ
      have hANeTau : a ≠ transfer16.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a hA hANeTau]
      refine ⟨ZeroEstimates.ConeBounds.nondegenerate_update_unimodular ih'.1 (hNoneNeSomeInr a) s, ?_⟩
      rw [← ih'.2]
      have hForAllMeasures : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ),
          transfer16.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ transfer16.b (some (.inr transfer16.j), a) m μ := by
        intro m μ _
        simp [ProfilePerturbationData.b, transfer16.eq a hANeTau]
      have hConeStep := Cone.cone_update_eq (w.toBase5.sys P hP) hb (hNoneNeSomeInr a) (0 : Fin 2) hForAllMeasures 1 s ih'.1
      rw [← hConeStep]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [rowShear2]
      · simp [rowShear2, Function.update_apply, hi]
  have hEqHInsertErase : shiftDistinguishedCoordinate transfer16 E s = H (insert transfer16.τ (Finset.univ.erase transfer16.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, shiftDistinguishedCoordinate]
    · simp [H, shiftDistinguishedCoordinate]
  rw [hEqHInsertErase, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem shift_coord_model_eq_row_shear_scale (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.toBase5.coneSum2 P sc.n transfer16.b (shiftDistinguishedCoordinate transfer16 E s) =
      w.toBase5.coneSum2 P sc.n transfer16.b (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) s) := by
  have hb : ∀ i, IsDecreasingProfile sc.n (transfer16.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := transfer16.toBoundedStep i
    refine ⟨fun m => ?_, ⟨transfer16.betaScale2.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [ProfilePerturbationData.b, hz m hm']
  exact shift_coord_model_eq_row_shear transfer16 P hP sc.n hb E hE s

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
