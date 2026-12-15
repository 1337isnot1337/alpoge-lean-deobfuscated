/- Reading edition
For two nondegenerate input pairs depending on disjoint index sets, bounds the squared
distance from the pushed evaluation to the family value by half the squared distance
between the two pushed evaluations.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.DisjointSupportSquareBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem pushed_eval_sq_dist_le_half (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (Q α))) (X : SampleDomain → ∀ α, ZMod (Q' α))
    (A₁ A₂ : SampleDomain → ∀ α, ZMod (Q α)) (h₁ : Uniform2 (pair2 X A₁)) (h₂ : Uniform2 (pair2 X A₂)) {I I₁ : Finset CoordSlot}
    (hd : Disjoint I I₁) (hI : DependsOn (pair2 X A₁) (I : Set CoordSlot)) (hI₁ : DependsOn A₂ (I₁ : Set CoordSlot)) :
    dist (pushedEval v ρ₀ Y (pair2 X A₁)) ((pushNodeFamily Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (pushedEval v ρ₀ Y (pair2 X A₁)) (pushedEval v ρ₀ Y (pair2 X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set CoordSlot) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := pushedEval v ρ₀ Y (pair2 X A₁) with hy₁
  set y₂ := pushedEval v ρ₀ Y (pair2 X A₂) with hy₂
  have hz₁ : (pushNodeFamily Q' v ρ₀ Y).Y X = stabilizerProj X y₁ := push_apply_of_nondegenerate_pair (pairedFamily v ρ₀ Y) X A₁ h₁
  have hz₂ : (pushNodeFamily Q' v ρ₀ Y).Y X = stabilizerProj X y₂ := push_apply_of_nondegenerate_pair (pairedFamily v ρ₀ Y) X A₂ h₂
  set z := (pushNodeFamily Q' v ρ₀ Y).Y X with hz
  have hb : supportProj I y₂ = z := by
    rw [hz₂]; exact support_proj_eq_stabilizer_proj hd hX hI₁ (pushedEval_fixed v ρ₀ Y (pair2 X A₂) h₂)
  have hL : SupportedOn I y₁ := Invariant2.supported_on_of_depends_on (pushedEval_fixed v ρ₀ Y (pair2 X A₁) h₁) hI
  have hK₁ := subcone_projection_estimates (supported_on_closed_subcone (X := w.A.M.F) I).1 (supported_on_closed_subcone (X := w.A.M.F) I).2 y₂
  have hK := subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := w.A.M.F) X).1 (stabilizer_fixed_closed_subcone (X := w.A.M.F) X).2 y₁
  have e1 : pairing2 y₂ y₁ ≤ pairing2 z y₁ := by
    have : pairing2 y₂ y₁ ≤ pairing2 (supportProj I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : pairing2 y₁ z = norm2 z ^ 2 := by
    have : pairing2 y₁ (stabilizerProj X y₁) = norm2 (stabilizerProj X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : norm2 y₁ = norm2 y₂ := normFromZero_eq_of_nondegenerate (pairedFamily v ρ₀ Y) (pair2 X A₁) (pair2 X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, pairing2 a b = pairing2 b a := by
    intro a b; unfold pairing2; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = norm2 y₁ ^ 2 + norm2 z ^ 2 - 2 * pairing2 y₁ z := by unfold pairing2; ring
  have d2 : dist y₁ y₂ ^ 2 = norm2 y₁ ^ 2 + norm2 y₂ ^ 2 - 2 * pairing2 y₁ y₂ := by unfold pairing2; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end ZetaTheory.GradedFlag.DisjointSupportSquareBound
