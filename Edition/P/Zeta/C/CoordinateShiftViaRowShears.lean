/- Reading edition
A row update `w.updateRow α (w α + c • w γ)` is left multiplication by the row shear
matrix `rowShear3 α γ c`, which has determinant one when `α ≠ γ`. The frame statement
`frame_row_shear_of_shear_base` then follows from the assumed left invariance input and
the assumed shear base law. Neither input is proved here.
Warning: `rowShear3` is a general row shear matrix over any commutative ring. The
namespaces `WittVectors` and `WittCoordinates2` state no Witt vector construction in
this file.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction

namespace FrameRowShearOfShearBase

def rowShear3 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_row_shear {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (rowShear3 α γ c).det = 1 := by
  have hSingleEqIdentityRow : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold rowShear3
  rw [hSingleEqIdentityRow α, hSingleEqIdentityRow γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem update_row_add_smul_eq_shear_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = rowShear3 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShear3, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [rowShear3, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end FrameRowShearOfShearBase

theorem frame_row_shear_of_shear_base : FrameRowShearOfShearBase := by
  intro hN hLeftInvariance hSB p _ _ W n ζ ξ κ hn hp hex hPushforward hT hU A σ _ _ _ _ Z w a α γ i χ hAlphaNeGamma fibreInterpInt hw hComp
  rw [FrameRowShearOfShearBase.update_row_add_smul_eq_shear_mul]
  refine hLeftInvariance hN p W n ζ ξ κ hn hp hex hPushforward hT (FrameRowShearOfShearBase.rowShear3 α γ ((p : WittRing2 p) ^ i * χ)) a ?_ ?_ Z w fibreInterpInt hw
  · rw [FrameRowShearOfShearBase.det_row_shear hAlphaNeGamma]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hPushforward hT hU E a α γ i χ hAlphaNeGamma hE hComp

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
