/- Reading edition
Shows nondegenerate pairs hit every value, unimodular row changes act on projective forms
with unit determinant, and a residue is a unit exactly when its leading digit is nonzero.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_of_nondegenerate_pair {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := Uniform2.surjective h (x, y)
  simp only [pair2, Prod.mk.injEq] at hω
  exact ⟨ω, hω.1, hω.2⟩

theorem exists_unimodular_form_change (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, ratio_scalar_descends (g 0) ![E₁, E₂] ω = α * projectiveForm E₁ E₂ v ω + β * projectiveCompanion E₁ E₂ v ω) ∧
      (∀ ω, ratio_scalar_descends (g 1) ![E₁, E₂] ω = γ * projectiveForm E₁ E₂ v ω + δ * projectiveCompanion E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty =>
    refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [ratio_scalar_descends, projectiveForm, projectiveCompanion, Fin.sum_univ_two]
      ring
    · simp [ratio_scalar_descends, projectiveForm, projectiveCompanion, Fin.sum_univ_two]
      ring
    · have : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [this]
      exact hg.neg
  | coe s =>
    refine ⟨g 0 0, g 0 1 - g 0 0 * (s.val : ZMod (p ^ n)), g 1 0, g 1 1 - g 1 0 * (s.val : ZMod (p ^ n)),
      fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [ratio_scalar_descends, projectiveForm, projectiveCompanion, Fin.sum_univ_two]
      ring
    · simp [ratio_scalar_descends, projectiveForm, projectiveCompanion, Fin.sum_univ_two]
      ring
    · have : g 0 0 * (g 1 1 - g 1 0 * (s.val : ZMod (p ^ n))) - (g 0 1 - g 0 0 * (s.val : ZMod (p ^ n))) * g 1 0 =
          g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      rw [this]
      exact hg

theorem slot_compression_zero_eq_val_cast2 (x : ZMod (p ^ n)) : slotCompression p 0 x = (x.val : ZMod p) := by
  simp [slotCompression]

theorem isUnit_of_digit_ne_zero (x : ZMod (p ^ n)) (hx : slotCompression p 0 x ≠ 0) : IsUnit x := by
  rw [slot_compression_zero_eq_val_cast2] at hx
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ x.val := fun h => hx ((ZMod.natCast_eq_zero_iff x.val p).2 h)
  have hcop : Nat.Coprime x.val (p ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hcop
  rwa [ZMod.natCast_zmod_val] at this

theorem exists_mul_p_of_digit_zero (x : ZMod (p ^ n)) (hx : slotCompression p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [slot_compression_zero_eq_val_cast2] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  push_cast
  rfl

end ZeroEstimates.Cone
