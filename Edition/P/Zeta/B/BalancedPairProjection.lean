/- Reading edition
Shows that surjective homomorphisms between finite additive groups are balanced, proves
surjectivity of projecting a box onto a pair's two coordinates, and deduces nondegeneracy
of the projected basis pair.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

variable {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)

theorem isBalancedMap_of_surjective_hom {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : isBalancedMap φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem surjective_box_pairCoord (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (pairCoord3 e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (pairCoord3 e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (pairCoord_injective e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (pairCoord3 e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (pairCoord_injective e π)) y i

theorem nondegenerate_basis_pair {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : SampleDomain → Box Q} {Z : SampleDomain → Box N}
    (h : Uniform2 (pair2 B' Z)) (π : Pl) :
    Uniform2 (pair2 (fun o i => B' o (pairCoord3 e π i)) (fun o i => Z o (pairCoord3 e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (pairCoord3 e π i))) × (∀ i : Fin 2, ZMod (N (pairCoord3 e π i))) :=
    { toFun := fun x => (fun i => x.1 (pairCoord3 e π i), fun i => x.2 (pairCoord3 e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := surjective_box_pairCoord e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := surjective_box_pairCoord e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact TransferCertificate.nondegenerate_comp_balanced (isBalancedMap_of_surjective_hom φ hφ) _ h

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound
