import RationalAbc.LocalEstimate.DoubleModel
import RationalAbc.LocalEstimate.BoundedWeightTransfer

/-!
# Matrices on the two copies

The graph of a two by two matrix A is the image of the column of blocks
(I, A). Flattening the repeated space lets us express this using one
ordinary coordinate map in the old model. The resulting endomorphism
acts on the new coordinate index and preserves every repeated subspace.

This gives a direct alternative to the general independence argument
used by P.M70192:62–69. The aim is to apply bounded weight transfer on
the doubled model. Here we just construct its representation.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
variable {K : Type} [Field K] (M : ValuedSpace.{0} K)

private def graphColumn (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix ((Unit ⊕ Unit) × Fin 2) (Fin 2) K :=
  fun r j => Sum.elim (fun _ => (1 : Matrix (Fin 2) (Fin 2) K) r.2 j)
    (fun _ => A r.2 j) r.1

private theorem graph_apply (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → M.W) :
    matrixAction M.W (graphColumn A) x = fun r =>
      (Sum.elim (fun _ => x) (fun _ => matrixAction M.W A x) r.1) r.2 := by
  funext r
  rcases r with ⟨i, k⟩
  cases i
  · exact congrFun (matrixAction_one_apply (R := K) x) k
  · rfl

def act (A : Matrix (Fin 2) (Fin 2) K) : (space M).toSubmoduleModel.endomorphismAlgebra := by
  refine ⟨matrixAction M.W A, ?_⟩
  let Γ := (flattenBlock (M := M.toSubmoduleModel) (κ := Fin 2) (ι := Unit ⊕ Unit)).symm
    ((⊤ : M.Sub (Fin 2)).map (graphColumn A))
  refine ⟨Γ.1, Γ.2, fun x => ?_⟩
  change x ∈ Γ.1 ↔ x (.inr ()) = matrixAction M.W A (x (.inl ()))
  refine (mem_flattenBlock_symm (M := M.toSubmoduleModel)
    (B := (⊤ : M.Sub (Fin 2)).map (graphColumn A)) (x := x)).trans ?_
  rw [Sub.mem_map2]
  constructor
  · rintro ⟨u, _, h⟩
    rw [graph_apply] at h
    have l : u = x (.inl ()) := funext fun k => congrFun h (.inl (), k)
    have r : matrixAction M.W A u = x (.inr ()) := funext fun k => congrFun h (.inr (), k)
    rw [← l, r]
  · intro h
    refine ⟨x (.inl ()), trivial, ?_⟩
    refine (graph_apply M A (x (.inl ()))).trans ?_
    funext r
    rcases r with ⟨i, k⟩
    rcases i with ⟨⟩ | ⟨⟩
    · rfl
    · exact congrFun h.symm k

abbrev EndPair := (space M).toSubmoduleModel.endomorphismAlgebra

@[simp] theorem act_one : act M 1 = 1 := Subtype.ext (matrixAction_one (W := M.W))
@[simp] theorem act_zero : act M 0 = 0 := Subtype.ext (matrixAction_zero (W := M.W))

theorem act_mul (A B : Matrix (Fin 2) (Fin 2) K) :
    act M (A * B) = act M A * act M B := Subtype.ext (matrixAction_mul (W := M.W) A B)

theorem act_add (A B : Matrix (Fin 2) (Fin 2) K) :
    act M (A + B) = act M A + act M B := Subtype.ext (matrixAction_add (W := M.W) A B)

theorem act_smul (c : K) (A : Matrix (Fin 2) (Fin 2) K) :
    act M (c • A) = c • act M A := Subtype.ext (matrixAction_smul (W := M.W) c A)

def representation : SpecialLinearGroup (Fin 2) K →* (EndPair M)ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun g => act M g.1
    map_one' := act_one M
    map_mul' := fun g h => act_mul M g.1 h.1 }

theorem representation_action (g : SpecialLinearGroup (Fin 2) K) :
    (representation M g).1 = act M g.1 := rfl

theorem stable (A : Matrix (Fin 2) (Fin 2) K) (T : M.Sub Unit) :
    Stabilizes (act M A) ((repeatHom M).app Unit T) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Sub.mem_mapEnd.1 hy
  refine mem_repeatSubspace.2 fun i => ?_
  have h : (∑ j : Fin 2, A i j • (fun u => (x u : Fin 2 → M.W) j)) ∈ T.1 :=
    T.1.sum_mem (fun j _ => T.1.smul_mem (A i j) (mem_repeatSubspace.1 hx j))
  change (fun u => matrixAction M.W A (x u) i) ∈ T.1
  rw [show (fun u => matrixAction M.W A (x u) i) =
      (∑ j : Fin 2, A i j • (fun u => (x u : Fin 2 → M.W) j)) from by
    funext u
    change (∑ j : Fin 2, A i j • (x u : Fin 2 → M.W) j) = _
    simp only [Finset.sum_apply, Pi.smul_apply]]
  exact h

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
