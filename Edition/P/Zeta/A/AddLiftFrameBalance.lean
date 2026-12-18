/- Reading edition
Shows that adding a frame-transformed lifted residue to a second residue coordinate gives
a balanced map, and that this transformation preserves uniformity of paired random residue
vectors. The name `nondegenerate_addLift_frame_pair` states uniformity, not
nondegeneracy.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.OffsetEmbeddingComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem isBalanced_addLift_frame (v : IntegralProjectivePoint) :
    isBalancedMap (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => addLift p.2 (transformRows v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // addLift p.2 (transformRows v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((transformRows v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [addLift]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [addLift] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem nondegenerate_addLift_frame_pair (v : IntegralProjectivePoint) (P : SampleDomain → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : SampleDomain → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : Uniform2 fun o => (P o, R o)) :
    Uniform2 fun o => (addLift (P o).2 (transformRows v (lift (P o).1)), addLift (R o).2 (transformRows v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      isBalancedMap (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => addLift p.2 (transformRows v (lift p.1))) :=
    fun {a' b'} _ _ => isBalanced_addLift_frame (a := a') (b := b') v
  have hBalancedPair : isBalancedMap (fun quad : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (addLift quad.1.2 (transformRows v (lift quad.1.1)), addLift quad.2.2 (transformRows v (lift quad.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {quad : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (addLift quad.1.2 (transformRows v (lift quad.1.1)), addLift quad.2.2 (transformRows v (lift quad.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // addLift p.2 (transformRows v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // addLift p.2 (transformRows v (lift p.1)) = y} :=
      { toFun := fun quad => (⟨quad.1.1, congrArg Prod.fst quad.2⟩, ⟨quad.1.2, congrArg Prod.snd quad.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact nondegenerate_comp_balanced hBalancedPair (fun o => (P o, R o)) hPR

end ZetaTheory.GradedFlag.OffsetEmbeddingComparison
