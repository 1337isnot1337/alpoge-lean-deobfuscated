/- Reading edition
Constructs a continuous least-upper-bound map to package a place embedding into a place
structure and assembles existence of a cone input from both a full limit model and an
imported model.
-/

module
public import P.Auxiliary.P.PointModelPairIndexTransfer
public import P.Auxiliary.F.FullModelFromLimitConstruction
public import P.Auxiliary.F.FlagChainLocalDefectBound
public import P.Auxiliary.A.AlgClosurePointReductionExistence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PlaceEmbedding.exists_continuous_lub_map {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 = 1) :
    ∃ lubMap : M.F → T.X, Continuous lubMap ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (b.placeImage (y.step β))) (lubMap y).pt.1 := by
  exact T.exists_continuous_lub_map (𝔏 := M.Sub Unit) hm b.placeImage (fun S => (b.pure S).1) fun S => (b.pure S).2

def PlaceEmbedding.stageFactor {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 = 1) : IndexSet (M.Sub Unit) where
  T := T
  mass_eq_one := hm
  placeImage := b.placeImage
  pure S := (b.pure S).1
  valFrobenius S := (b.pure S).2
  B := Set.univ
  closed_convex_nonempty := haveI : Nonempty T.X := ⟨(b.exists_continuous_lub_map hm).choose 0⟩; ClosedConvexSet.univ2
  lubMap := (b.exists_continuous_lub_map hm).choose
  lifted_point_mem_C _ := trivial
  lubContinuous := (b.exists_continuous_lub_map hm).choose_spec.1
  lubMapSpec := (b.exists_continuous_lub_map hm).choose_spec.2

theorem Full2.nonempty_cone_input (Z : Full2) : Nonempty ArithmeticModel := by
  let D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local_of_prime ℓ.2).some
  let R : ∀ P : Nat.Primes, FrobeniusPointReduction Z.toEquivariantModel2 (D P).placeEmbedding (algClosureZMod P) :=
    fun P => (Full2.Local2.frobeniusPointReduction_nonempty P (D P)).some
  have hm : Z.M.mass2 = 1 := Z.toEquivariantModel2.mass
  exact ⟨{ Z.toEquivariantModel2 with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.approxClosure (stepSet PartitionPath.IsFinitelyAdapted Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).placeEmbedding.stageFactor hm
    shiftEq := fun _ => rfl
    shiftOverlap := fun ℓ => Full2.Local2.place_tree_compatible ℓ.2 (D ℓ)
    placeImage := fun ℓ => (D ℓ).placeEmbedding.placeImage
    embeddingEq := fun _ _ => rfl
    pure2 := fun ℓ _ _ S => (D ℓ).placeEmbedding.pure S
    blockSum3 := fun ℓ _ _ _ _ => (D ℓ).placeEmbedding.blockSum
    frobeniusLift_comap := fun ℓ _ _ _ _ => (D ℓ).placeEmbedding.comap
    map_frobenius_lift2 := fun ℓ _ _ _ _ => (D ℓ).placeEmbedding.map
    localAction := fun ℓ => (D ℓ).act
    actionCompat := fun ℓ g ι _ S => Full2.Local2.action_frobenius_lift_comm ℓ.2 (D ℓ) g S
    transportBound := Z.exists_transport_entropy_bound D
    res := fun P => (R P).res
    red := fun P => (R P).red
    dim_red := fun P => (R P).dim_red
    redStep := fun P => (R P).redStep
    map_renaming_eq_action := fun P => (R P).map_renaming_eq_action
    red_add := fun P => (R P).red_add
    red_shift_bounds := fun P => (R P).red_shift_bounds }⟩

theorem cone_input_of_imported_model (m : ImportedModel) : Nonempty ArithmeticModel :=
  let ⟨n⟩ := m.toPointModel2.nonempty_pairIndex_of_binary
  let ⟨p⟩ := n.limitConstruction_nonempty
  let ⟨z⟩ := p.limitConstruction_full_nonempty
  z.nonempty_cone_input

end AuxiliaryTheory
