/- Reading edition
Defines a permutation in product coordinates using fiberwise permutations and a
second-coordinate permutation, proves its evaluation rule, and defines a Boolean port
selector.
-/

module
public import Q.AdditionalResults.P.PermutationIndexPartitionAndSwaps
public import Q.AdditionalResults.C.ComparatorLayersAndKeyConsistency
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def fiberPerm {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma fiberPerm_apply {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    fiberPerm ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [fiberPerm]

def selectPort {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end FiniteConstructions
