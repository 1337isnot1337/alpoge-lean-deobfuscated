/- Reading edition
Defines unit level weights on indexed frame slots, computes them at zero and successor
levels, and evaluates Gram pairings of their images as min of the levels times κ for equal
indices, zero otherwise.
-/

module

public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ κ₁ : ℝ}
  {l : ℝ≥0} {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → SampleDomain → ZMod (p ^ n)}

def levelWeight2 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q =>
  if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem levelWeight_zero (α : τ) : levelWeight2 n α 0 = 0 := by
  funext q
  simp [levelWeight2]

omit [Fintype τ] in
theorem levelWeight_succ (α : τ) (i : Fin n) : levelWeight2 n α (i + 1) = Pi.single (α, i) 1 := by
  funext q
  simp [levelWeight2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws ζ κ κ₁ l) (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by
  simpa using h.smul E 0 0 hE

theorem zeta_finset_sum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = coneSum s fun k => ζ E (a k) := by
  rw [coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simpa using zeta_zero h hE
  | cons k l ih => simp [h.add E _ _ hE, ih]

theorem zeta_levelWeight_succ (α : τ) (i : Fin n) :
    ζ E (levelWeight2 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  rw [levelWeight_succ, h.sub E (⟨fun _ => α, fun _ _ _ => rfl⟩ : Unit ↪ τ) _ hE fun q hq => ?_]
  · congr 1
    funext q
    simp [Pi.single_apply, Prod.ext_iff]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨(), rfl⟩

theorem gram_zeta_add_right (a b c : τ × Fin n → ℝ≥0) :
    pairing2 (ζ E a) (ζ E (b + c)) = pairing2 (ζ E a) (ζ E b) + pairing2 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem gram_zeta_levelWeight (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    pairing2 (ζ E (levelWeight2 n α i)) (ζ E (levelWeight2 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  obtain _ | i := i
  · simp [levelWeight_zero, zeta_zero h hE]
  obtain _ | k := k
  · simp [levelWeight_zero, zeta_zero h hE]
  rw [show levelWeight2 n α (i + 1) = _ from levelWeight_succ α ⟨i, hi⟩,
    show levelWeight2 n γ (k + 1) = _ from levelWeight_succ γ ⟨k, hk⟩, h.gram E _ _ hE,
    Fintype.sum_eq_single (α, ⟨i, hi⟩) fun x hx => by simp [hx],
    Fintype.sum_eq_single (γ, ⟨k, hk⟩) fun y hy => by simp [hy]]
  simp [EffectiveMixedShimuraModelForm.blockMinGram, min_add_add_right]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
