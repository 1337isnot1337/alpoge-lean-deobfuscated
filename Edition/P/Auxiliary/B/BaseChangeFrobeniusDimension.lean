/- Reading edition
Proves a dimension invariance theorem for linear matrix images of submodules base-changed
from the prime field ZMod P to its algebraic closure.
-/

module

public import P.Auxiliary.B.BaseChangeOfDimensionTheories
public import P.Auxiliary.B.BlockMatrixDimensionInvariance
public import P.Auxiliary.C.ConeInputAndLocalPlaceData

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
open ScalarExtension

universe u

theorem FiniteRankModel.BaseChange.dim_map_frobenius (P : Nat.Primes) [Fact P.1.Prime] {M : FiniteRankModel.{u} (ZMod P.1)} {N : FiniteRankModel.{u} (algClosureZMod P)}
    (B : FiniteRankModel.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (algClosureZMod P)) (A : M.Sub ι) :
    FiniteRankModel.size2 (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = FiniteRankModel.size2 (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (algClosureZMod P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (algClosureZMod P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let tMatrix : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (algClosureZMod P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (algClosureZMod P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : tMatrix.map F.val = t := by ext k i; rfl
  have h2 : (tMatrix.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (tMatrix k i) : F) : algClosureZMod P) = t k i ^ P.1
    change (((tMatrix k i) ^ P.1 : F) : algClosureZMod P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b tMatrix A
  have r2 := B.reg F b (tMatrix.map σ) A
  have hSigmaApp := card_mul_dim_restrict_matrix_embed (M := M) σ b b tMatrix A
  rw [h1] at r1
  rw [h2] at r2
  change _ = FiniteRankModel.size2 (M := M) ((SubmoduleModel.Sub.stack fun _ => A).map (restrictMatrix b tMatrix)) at r1
  change _ = FiniteRankModel.size2 (M := M) ((SubmoduleModel.Sub.stack fun _ => A).map (restrictMatrix b (tMatrix.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' hSigmaApp

end AuxiliaryTheory
