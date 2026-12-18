/- Reading edition
For a mass-one model, extends a place embedding continuously using least upper bounds of shifted
steps for finite-range filtrations. Either Full2 or ImportedModel gives an arithmetic model.
-/

module

public import P.Auxiliary.P.PairIndexModelFromBinary
public import P.Auxiliary.L.LimitConstructionFullData
public import P.Auxiliary.T.TransportEntropyBound
public import P.Auxiliary.L.LocalFrobeniusPointReduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PlaceEmbedding.exists_continuous_lub_map {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 = 1) :
    ∃ filtrationLift : M.F → T.X, Continuous filtrationLift ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (b.placeImage (y.step β))) (filtrationLift y).pt.1 :=
  T.exists_continuous_lub_map (𝔏 := M.Sub Unit) hm b.placeImage (fun S => (b.pure S).1) fun S => (b.pure S).2

def PlaceEmbedding.toFiltrationPlace {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) (hm : M.mass2 =
    1) : FiltrationPlace (M.Sub Unit) where
  T := T
  mass_eq_one := hm
  placeImage := b.placeImage
  pure S := (b.pure S).1
  growthRate_placeImage S := (b.pure S).2
  B := Set.univ
  closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨IntegrableChain.o, trivial⟩⟩
  filtrationLift := (b.exists_continuous_lub_map hm).choose
  filtrationLift_mem_B _ := trivial
  continuous_filtrationLift := (b.exists_continuous_lub_map hm).choose_spec.1
  filtrationLift_isLUB := (b.exists_continuous_lub_map hm).choose_spec.2

theorem Full2.nonempty_arithmeticModel (Z : Full2) : Nonempty ArithmeticModel := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local_of_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, FrobeniusPointReduction Z.toEquivariantModel2 (D P).placeEmbedding (algClosureZMod P) :=
    fun P => ((D P).frobeniusPointReduction_nonempty P).some
  exact ⟨{
    toEquivariantModel := Z.toEquivariantModel2
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).placeEmbedding.toFiltrationPlace Z.rep.mass
    pl_B_eq_univ := fun _ => rfl
    place_map_smul_eq_scale := fun ℓ => (D ℓ).is_padic_scaling ℓ.2
    placeImage := fun ℓ => (D ℓ).placeEmbedding.placeImage
    embeddingEq := fun _ _ => rfl
    pure2 := fun ℓ => (D ℓ).placeEmbedding.pure
    placeImage_blockSum := fun ℓ => (D ℓ).placeEmbedding.blockSum
    placeImage_inf_comap := fun ℓ => (D ℓ).placeEmbedding.comap
    map_placeImage_le := fun ℓ => (D ℓ).placeEmbedding.map
    localAction := fun ℓ => (D ℓ).act
    actionCompat := fun ℓ g _ _ S => (D ℓ).act_placeImage_comm ℓ.2 g S
    matrixCondition := Z.exists_transport_entropy_bound D
    res := fun P => (r P).res
    red := fun P => (r P).red
    dim_red := fun P => (r P).dim_red
    redStep := fun P => (r P).redStep
    map_renaming_eq_action := fun P => (r P).map_renaming_eq_action
    red_blockSum := fun P => (r P).red_blockSum
    red_map_bounds := fun P => (r P).red_map_bounds }⟩

theorem nonempty_arithmeticModel_of_imported (m : ImportedModel) : Nonempty ArithmeticModel :=
  let ⟨m'⟩ := m.toPointModel2.nonempty_pairIndex_of_binary
  let ⟨P⟩ := m'.limitConstruction_nonempty
  let ⟨Z⟩ := P.limitConstruction_full_nonempty
  Z.nonempty_arithmeticModel

end AuxiliaryTheory
