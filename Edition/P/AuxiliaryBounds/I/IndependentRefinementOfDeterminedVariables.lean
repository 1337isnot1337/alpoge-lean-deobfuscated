/- Reading edition
Shows that if one nondegenerate variable determines another, an independent finite
variable exists so that the pair and the second variable determine each other.
-/

module
public import P.AuxiliaryBounds.L.LayeredSumThresholdSplitting
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem exists_independent_refinement {Z : SampleDomain → Γ} {E : SampleDomain → Δ} (hDataZ : Uniform2 Z) (hE : Uniform2 E) (h : determinedBy E Z) :
    ∃ (m : ℕ) (Y : SampleDomain → Fin m), Indep E Y ∧ determinedBy (pair2 E Y) Z ∧ determinedBy Z (pair2 E Y) := by
  classical
  have hs : Function.Surjective Z := Uniform2.surjective hDataZ
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have hEEq : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary SampleDomain)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary SampleDomain)⟩
  have hFiberCard : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : prob (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have hEventEq : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [hEEq ω]
    rw [hEventEq, prob_uniform_pred hDataZ (fun a => f a = d), FiniteEntropy.prob] at h1
    rw [Fintype.card_subtype]
    have hCardGammaPos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have hCardDeltaPos : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff hCardGammaPos.ne' hCardDeltaPos.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (hFiberCard d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : pair2 E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact hEEq ω) rfl
    have hu : Uniform2 (pair2 E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact Locality.nondegenerate_comp_equiv hDataZ Φ
    exact (nondegenerate_pair_iff.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [pair2, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [pair2, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← hEEq, ← hEEq]
    exact hω.1

end ZeroEstimates.Cone
