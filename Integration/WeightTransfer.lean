import P.M46214
import P.M81211

/-!
# Weighted-degree preservation and polynomial-lift equivariance for the base-variable embedding

The first two generic Witt vectors occupy the left summand of the variable
index. Their inclusion acts by renaming coordinates. Checking this on the
generators shows that the lift commutes with the inclusion and transfers
the degree bound for the restricted weight function.

The named argument w103486 in the first lemma is the original function's
input depth. It must retain the spelling expected by that upstream API.
-/

noncomputable section
open MvPolynomial w357961.w560388.w846893

namespace RationalAbcReading.Original

open w357961.w560388.w846893.w270500 renaming
  w405203 → mapCoordIndex,
  w195429 → ev_genericWitt_eq_rename,
  w023259 → wittMap_rename_genericWitt,
  w682818 → rename_mem_weightedSubmodule
open w357961.w560388.w846893 renaming
  w158898 → constantDepth,
  w317477 → wittVariables,
  w199037 → frobeniusLift,
  v129527 → WittCoordinatePolynomial,
  w271546 → weightAtMost
open w439130.w564828 renaming
  w392405 → embedTwoVariables,
  w937576 → VariableIndex,
  w909268 → WeightTransferSpec

-- Project 11 · P.M65465 · lines 9–43
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

-- Identify the evaluation map with coordinate renaming along the left inclusion.
omit [Fact p.Prime] in
private theorem embed_eq_rename :
    embedTwoVariables p K r m = rename (mapCoordIndex (Sum.inl : Fin 2 → VariableIndex r)
      (w103486 := constantDepth 2 (m + 1)) (dep := fun _ : VariableIndex r => m + 1) fun _ => rfl) :=
  ev_genericWitt_eq_rename (p := p) _

private theorem wittMap_embed_genericWitt (i : Fin 2) :
    WittVector.map (embedTwoVariables p K r m).toRingHom (wittVariables p (constantDepth 2 (m + 1)) K i) =
      wittVariables p (fun _ : VariableIndex r => m + 1) K (.inl i) := by
  rw [embed_eq_rename]
  exact wittMap_rename_genericWitt _ i

-- Check the two algebra homomorphisms on polynomial generators.
private theorem embed_polyLift (f : MvPolynomial (Fin 2) K) :
    embedTwoVariables p K r m (frobeniusLift p _ K f) = frobeniusLift p _ K (rename Sum.inl f) := by
  have key : (embedTwoVariables p K r m).comp (frobeniusLift p (constantDepth 2 (m + 1)) K) =
      (frobeniusLift p (fun _ : VariableIndex r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, frobeniusLift, frobeniusLift, aeval_X, aeval_X, map_pow,
      ← wittMap_embed_genericWitt p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem embed_mem_weightedSubmodule (τ : VariableIndex r → ℝ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
    (hP : P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ) : embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ := by
  rw [embed_eq_rename]
  exact rename_mem_weightedSubmodule (ω := τ) _ hP

end

theorem weight_transfer : WeightTransferSpec := fun p _ K _ r m =>
  ⟨embed_mem_weightedSubmodule p K r m, embed_polyLift p K r m⟩

end RationalAbcReading.Original

end
