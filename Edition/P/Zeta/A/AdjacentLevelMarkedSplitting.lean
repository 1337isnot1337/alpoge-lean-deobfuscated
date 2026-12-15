/- Reading edition
Builds a marked model that splits each label at adjacent levels s and s+1, and shows that
moving one unit of exponent from level s to s+1 preserves admissibility and level profile
ordering.
-/

module
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {m : ℕ}

def OffAdjacentLevels (m s : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // (α.2 : ℕ) ≠ s ∧ (α.2 : ℕ) ≠ s + 1}

def adjacentLevelMarking (m s : ℕ) (hs : s < m) (Λ : Type) [DecidableEq Λ] : PairDecomposition Λ (OffAdjacentLevels m s Λ) (Λ × Fin (m + 1)) where
  toFun := fun x => match x with
    | Sum.inl (ℓ, i) => (ℓ, if i = 0 then ⟨s + 1, by omega⟩ else ⟨s, by omega⟩)
    | Sum.inr a => a.1
  invFun := fun α =>
    if h1 : (α.2 : ℕ) = s + 1 then Sum.inl (α.1, 0)
    else if h0 : (α.2 : ℕ) = s then Sum.inl (α.1, 1) else Sum.inr ⟨α, h0, h1⟩
  left_inv := by
    intro x
    rcases x with ⟨ℓ, i⟩ | ⟨α, h0, h1⟩
    · fin_cases i <;> simp
    · simp [h0, h1]
  right_inv := by
    intro α
    obtain ⟨ℓ, i⟩ := α
    by_cases h1 : (i : ℕ) = s + 1
    · simp only [h1, dite_true]
      simp [Fin.ext_iff, h1]
    · by_cases h0 : (i : ℕ) = s
      · simp [h1, h0, Fin.ext_iff]
      · simp [h1, h0]

def shiftExponentUp (e : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Function.update (Function.update e (s + 1) (e (s + 1) + 1)) s (e s - 1)

theorem adjacentLevelMarking_up_lo (s : ℕ) (hs : s < m) (ℓ : Λ) :
    (adjacentLevelMarking m s hs Λ).up ℓ = (ℓ, ⟨s + 1, by omega⟩) ∧ (adjacentLevelMarking m s hs Λ).lo ℓ = (ℓ, ⟨s, by omega⟩) := by
  constructor
  · first
      | rfl
      | simp [PairDecomposition.up, adjacentLevelMarking]
  · first
      | rfl
      | simp [PairDecomposition.lo, adjacentLevelMarking]

theorem adjacentMarking_dyadic_shift (s : ℕ) (hs : s < m) {e : ℕ → ℕ} (he : 1 ≤ e s) :
    (adjacentLevelMarking m s hs Λ).AdmissibleScale 2 (dyadicModulus m e) ∧
      (adjacentLevelMarking m s hs Λ).scaledModuli 2 (dyadicModulus m e) = dyadicModulus m (shiftExponentUp e s) := by
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by omega⟩
  refine ⟨⟨by norm_num, fun π => ?_⟩, ?_⟩
  · rw [(adjacentLevelMarking_up_lo (Λ := Λ) s hs π).2]
    show 2 ∣ 2 ^ e s
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  · funext α
    obtain ⟨ℓ, i⟩ := α
    have hsymm : (adjacentLevelMarking m s hs Λ).symm (ℓ, i) =
        if h1 : (i : ℕ) = s + 1 then Sum.inl (ℓ, 0)
        else if h0 : (i : ℕ) = s then Sum.inl (ℓ, 1) else Sum.inr ⟨(ℓ, i), h0, h1⟩ := rfl
    by_cases h1 : (i : ℕ) = s + 1
    · have hSuccNeSelf : s + 1 ≠ s := by omega
      simp only [PairDecomposition.scaledModuli, hsymm, h1, dite_true, dyadicModulus, shiftExponentUp, Function.update_apply, hSuccNeSelf,
        if_false, if_true]
      rw [pow_succ, mul_comm]
    · by_cases h0 : (i : ℕ) = s
      · simp only [PairDecomposition.scaledModuli, hsymm, h1, h0, dite_true, dite_false, dyadicModulus, shiftExponentUp,
          Function.update_apply, if_true]
        rw [hk, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
        simp
      · simp only [PairDecomposition.scaledModuli, hsymm, h1, h0, dite_false, dyadicModulus, shiftExponentUp, Function.update_apply,
          if_false]

theorem level_profile_lo_le_up (s : ℕ) (hs : s < m) (f : Λ → ℤ → ℕ) (ℓ : Λ) (k : ℤ) :
    let g : Λ × Fin (m + 1) → ℤ → ℕ := fun α k => f α.1 k + α.2 - m
    g ((adjacentLevelMarking m s hs Λ).lo ℓ) k ≤ g ((adjacentLevelMarking m s hs Λ).up ℓ) k ∧
      g ((adjacentLevelMarking m s hs Λ).up ℓ) k ≤ g ((adjacentLevelMarking m s hs Λ).lo ℓ) k + 1 := by
  intro g
  obtain ⟨hu, hl⟩ := adjacentLevelMarking_up_lo (Λ := Λ) s hs ℓ
  simp only [g, hu, hl, Fin.val_mk]
  constructor <;> omega

end ZetaTheory.MatrixExpBound
