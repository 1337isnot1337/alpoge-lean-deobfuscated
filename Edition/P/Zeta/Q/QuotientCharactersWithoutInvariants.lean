/- Reading edition
Constructs restricted and quotient representations and realizes a difference of subspace
traces as a character with no nonzero invariants when the smaller subspace contains all
fixed vectors.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces
public import P.Zeta.T.TraceDecompositionAlongSubspaces

@[expose] public section

namespace ZetaTheory.ZetaQuotients

noncomputable section

namespace QuotientCharacter

def restrictRepresentation {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])

def quotientRepresentation {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp [Module.End.mul_apply])

end QuotientCharacter

open QuotientCharacter

theorem exists_quotient_character_no_invariants {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = subspaceTrace Y (ρ g) - subspaceTrace U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := restrictRepresentation ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have hInvariant : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, quotientRepresentation σ U' hInvariant, fun g => ?_, ?_⟩
  ·
    have hTraceEq := trace_eq_restrict_add_quotient (σ g) U' (hInvariant g)
    have hTraceU : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (hInvariant g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (hInvariant g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [subspaceTrace, dif_pos (hY g), subspaceTrace, dif_pos (hU g), hTraceU]
    have hTraceY : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [hTraceY, hTraceEq]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, quotientRepresentation σ U' hInvariant g w = w := ((quotientRepresentation σ U' hInvariant).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with hWitness
    have hVMem : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have hVFixed : ∀ h, ρ h v = v := fun h => by
      rw [hWitness, map_smul, map_sum]
      congr 1
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v hVMem hVFixed
    have hMkZero : (Submodule.Quotient.mk (⟨v, hVMem⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have hSubtypeEq : (⟨v, hVMem⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [hWitness, σ, restrictRepresentation, Submodule.coe_sum]
    have hQuotientFixed : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [hSubtypeEq, ← Submodule.mkQ_apply, map_smul, map_sum] at hMkZero
    simp only [Submodule.mkQ_apply, hQuotientFixed, Finset.sum_const, Finset.card_univ] at hMkZero
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at hMkZero
    exact hMkZero

end

end ZetaTheory.ZetaQuotients
