/- Reading edition
Proves tagged row identities and that the trivial generator acts trivially, then shows
renaming group elements commute with the orbit frame combination by relabeling its
coordinate data.
-/

module

public import P.Zeta.F.FrameCombinationLawStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace RealizedCombinationRenaming

variable {p : ℕ} [Fact p.Prime]

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) :=
  rfl

theorem one_action_witt_vector {m : ℕ} (v : WittCoordinateVector p) : liftedGeneratorAction (1 : LinearGroup p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittRing2 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold liftedGeneratorAction
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [liftLevelVector, basisVector, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem tagged_witt_row_zero {A : Type} [Fintype A] (r : A → WittRing2 p) : embedWittRow r 0 = 0 := by
  simp [embedWittRow, Finsupp.finsetSum_apply, positiveIndexEmbedding]

theorem tagged_witt_row_tag_node {A : Type} [Fintype A] (r : A → WittRing2 p) (k : A) : embedWittRow r (positiveIndexEmbedding A k) = r k := by
  simp only [embedWittRow, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((positiveIndexEmbedding A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem exists_tag_node_of_tagged_witt_row_ne_zero {A : Type} [Fintype A] (r : A → WittRing2 p) (l : ℕ) (h : embedWittRow r l ≠ 0) :
    ∃ k, positiveIndexEmbedding A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [embedWittRow, Finsupp.finsetSum_apply, hl]

theorem is_primitive_tagged_witt_row_of_frame {A σ : Type} [Fintype A] {w : Matrix σ A (WittRing2 p)} (hw : HasIndependentResidueRows w) (α : σ) :
    (embedWittRow (w α)).IsPrimitive3 := by
  have hConstCoeffNeZero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hConstCoeffNeZero (funext h)
  exact ⟨positiveIndexEmbedding A l, by rw [tagged_witt_row_tag_node]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end RealizedCombinationRenaming

open RealizedCombinationRenaming in
theorem realized_combination_rename : RealizedCombinationRenaming := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hUAux R A σ _ _ _ Z w a g hGAux hw
  have hZ' : Uniform2 (fun ω α => rename2 g (fun ω α => Z α ω) ω α) := hGAux.rename2 g
  have line : ∀ α (j : Fin (m + 1)), (g * coordinateRenaming m Z) • mapFilt R.hφ (R.Λ.line (embedWittRow (w α)) ((j : ℕ) + 1)) =
      coordinateRenaming m (fun α => rename2 g (Z α)) • mapFilt R.hφ (R.Λ.line (embedWittRow (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hUAux R (coordinateRenaming m fun α => rename2 g (Z α)) (g * coordinateRenaming m Z) 1 (embedWittRow (w α))
      ((j : ℕ) + 1) (tagged_witt_row_zero _) (is_primitive_tagged_witt_row_of_frame hw α) (by omega) rfl (actOn_one _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_tag_node_of_tagged_witt_row_ne_zero _ l hl
        rw [rename_mul, hC p m Z hGAux k]
        exact (hC p m (fun α => rename2 g (Z α)) hZ' k).symm)
    rwa [one_action_witt_vector] at key
  unfold realizedCombination
  rw [smul_smul, PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext α
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext j
  rw [smul_comm (g * coordinateRenaming m Z), smul_comm (coordinateRenaming m _), line α j]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
