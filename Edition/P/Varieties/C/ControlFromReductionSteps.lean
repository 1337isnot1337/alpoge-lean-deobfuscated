/- Reading edition
Combines the imported assumptions and a chain of reduction statements on atlases, slopes,
subfoliations, zero estimates and constant fields to prove the control statement.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
noncomputable section
open IntermediateField Set UniformBounds2 MvPolynomial
open Coordinates4 (Qbar)

namespace ProjectiveVarieties2.K

theorem FinitelyGenerated.dropUnit {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : FinitelyGeneratedExtension F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : IsValuationAdaptedBasis k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), IsValuationAdaptedBasis F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := isTranscendenceBasis_sum_elim hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem FinitelyGenerated.exists_transcendenceBasis {F k : Type} [Field F] [Field k] [Algebra F k] (fg : FinitelyGeneratedExtension F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem control_of_reduction_chain : ImportedAssumptions → ControlOrDestabilizingDichotomy → EnergyConditionOfTransversality → DestabilizingSubfoliation2 → LocalAlgebraicityStatement → Count2 → FlatFrameDescent → CoordinateTransferStatement → ControlImpliesUniformization → ModelExistenceStatement →
    NoBoundsOnInvariantSubfield → ControlFromVanishingBounds := by
  intro o polyOfCoeffs hPermExpansion hPhaseFinite hCompact co cs re scaledBoxBudget detInvWeight hHeightOffdiag k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ coordForm gammaOrbit _ l m x π fg al hPiNeZero tm
  refine (polyOfCoeffs k E n q z D y μ coordForm gammaOrbit l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, hRelZero, hPhase, ignoreExtra⟩ := hPhaseFinite k E n z D μ X coordForm bu d0 (hPermExpansion k E n z D μ X coordForm bu l m x π hPiNeZero tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, hGenerated, ge, hAlg⟩ := cs k E n r z D η coordForm ignoreExtra.ind ignoreExtra.closed
    (co k E n r z D η coordForm ignoreExtra.ind ignoreExtra.closed (hCompact k E n z D μ X coordForm bu r n η c ε z ignoreExtra))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π coordForm hAlg hPiNeZero tm
  have := charZero_of_algebra k Ω
  let _ : Algebra Qbar E := ((algebraMap k E).comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k E := .of_algebraMap_eq' rfl
  let _ : Algebra Qbar Ω := ((algebraMap k Ω).comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower Qbar Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have hOrbit : IsAdmissibleRamification Ω y μ := ⟨top_unique fun a _ => le _ (gammaOrbit.1.ge trivial), gammaOrbit.2⟩
  have hAlgebraic : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have hFg := FinitelyGeneratedExtension.trans fg hGenerated
  obtain ⟨s, t, hs⟩ := FinitelyGenerated.exists_transcendenceBasis hFg
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := detInvWeight Ω E _ r q _ w D' y μ hFg hs hAlg ge hOrbit
    (scaledBoxBudget Ω E r q w D' y μ hAlg hOrbit l x hAlgebraic (ih r hPhase Ω q w D' y μ hAlg hOrbit l m' x π' hFg hAlgebraic p0 tm'))
  refine hHeightOffdiag k E n z D μ X coordForm bu r η c ε Ω w D' hRelZero ignoreExtra kl hAlg ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := FinitelyGenerated.dropUnit fg hd
  exact g.2.2 O n' u' i' h

end ProjectiveVarieties2.K
