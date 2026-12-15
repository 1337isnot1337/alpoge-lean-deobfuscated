/- Reading edition
Transports equivariant models along dimension-theory base changes to lift modulo-prime
reductions to algebraic closures and constructs a cone input whose place embeddings
preserve basic suprema with Frobenius-invariant reduction dimensions.
-/

module

public import P.Auxiliary.P.PlaceConstructionAndConeInput
public import P.Auxiliary.B.BaseChangeFrobeniusDimension
import P.Auxiliary.P.PlaceEmbeddingJoinAndPowerInvariance
import P.Auxiliary.F.FiltrationStepTransportAndModels
import P.Auxiliary.M.ModPrimePointReductionExistence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

section Estimates12
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem intMatrix_map_algebraMap {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

namespace FiniteRankModel.BaseChange
variable {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N) {ι : Type} [Fintype ι]

private def appOrderHom (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem rel_baseChange (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal, ValuedLattice.rel, val_eq_dim, ← InfHomClass.map_inf, B.hDimPreserved]
end FiniteRankModel.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem EquivariantModel.equivariant_baseChange (A : EquivariantModel K) {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange A.M N)
    {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ModelTransportData N (B.appOrderHom Unit) b where
  size2 := B.hDimPreserved Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hDimPreserved Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end Estimates12

theorem FrobeniusPointReduction.exists_algClosure_reduction (P : Nat.Primes) [Fact P.1.Prime] {A : EquivariantModel ℚ} {T : Closed2} {b : PlaceEmbedding A.M T}
    (r : FrobeniusPointReduction A b (ZMod P.1)) : ∃ r' : FrobeniusPointReduction A b (algClosureZMod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (algClosureZMod P)) (S : A.M.Sub κ),
      FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_base_change (K' := algClosureZMod P)
  obtain ⟨a, ha⟩ := B.exists_lifted_group_action ⟨r.res.act, r.res.hActDim⟩
  refine ⟨{ res := (r.res.equivariant_baseChange B fun g => ha g Unit).transportModel
            red := (B.appOrderHom _).comp r.red
            dim_red := fun S => (B.hDimPreserved _ _).trans (r.dim_red S)
            redStep := fun x c hx => congrArg (B.app Unit) (r.redStep x c hx)
            map_renaming_eq_action := fun g ι _ S => (congrArg (B.app ι) (r.map_renaming_eq_action g ι S)).trans (ha g ι _).symm
            red_add := fun S S' => (congrArg (B.app _) (r.red_add S S')).trans (B.app_prod _ _)
            red_shift_bounds := fun t S => ?_ }, fun t S => B.dim_map_frobenius P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.red_shift_bounds t S
  have e := B.mapComm (intMatrixCast (ZMod P.1) t) (r.red S)
  rw [intMatrix_map_algebraMap] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_baseChange _ _).trans_le rel)⟩

theorem Full2.exists_cone_input_sup_and_frobenius (Z : Full2) : ∃ A : ArithmeticModel,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.basicSubs, ∀ U' ∈ A.basicSubs, A.placeImage ℓ (U ⊔ U') = A.placeImage ℓ U ⊔ A.placeImage ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (algClosureZMod P)) (S : A.M.Sub κ),
      FiniteRankModel.size2 ((A.red P S).map (t.map (· ^ (P : ℕ)))) = FiniteRankModel.size2 ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local_of_prime ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : FrobeniusPointReduction Z.toEquivariantModel2 (D P).placeEmbedding (algClosureZMod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (algClosureZMod P)) (S : Z.toEquivariantModel2.M.Sub κ),
      FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; FrobeniusPointReduction.exists_algClosure_reduction P (D P).exists_mod_prime_reduction.some
  choose r hr using ex
  refine ⟨{
    toEquivariantModel := Z.toEquivariantModel2
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).placeEmbedding.stageFactor Z.rep.mass
    shiftEq := fun _ => rfl
    shiftOverlap := fun ℓ => (D ℓ).place_tree_compatible ℓ.2
    placeImage := fun ℓ => (D ℓ).placeEmbedding.placeImage
    embeddingEq := fun _ _ => rfl
    pure2 := fun ℓ => (D ℓ).placeEmbedding.pure
    blockSum3 := fun ℓ => (D ℓ).placeEmbedding.blockSum
    frobeniusLift_comap := fun ℓ => (D ℓ).placeEmbedding.comap
    map_frobenius_lift2 := fun ℓ => (D ℓ).placeEmbedding.map
    localAction := fun ℓ => (D ℓ).act
    actionCompat := fun ℓ g _ _ S => (D ℓ).action_frobenius_lift_comm ℓ.2 g S
    transportBound := Z.exists_transport_entropy_bound D
    res := fun P => (r P).res
    red := fun P => (r P).red
    dim_red := fun P => (r P).dim_red
    redStep := fun P => (r P).redStep
    map_renaming_eq_action := fun P => (r P).map_renaming_eq_action
    red_add := fun P => (r P).red_add
    red_shift_bounds := fun P => (r P).red_shift_bounds }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full2.Local2.frobeniusLift_sup_eq ℓ.2 (D ℓ) hx hx' a a'

end AuxiliaryTheory
