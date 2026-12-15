/- Reading edition
Shows that the arithmetic group action preserves Siegel space, irreducible subvarieties,
chain lengths and dimensions of special closures. These invariance facts are combined with
Lie-domain inputs to establish the torsion-values statement.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticInputs2

variable {g : ℕ}

private theorem castRat_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem action_mem2 (hL : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 δ.1 τ ∈ siegelProof g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem action_action (hL : GramDeterminantBounds) (δ ε : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 ε.1 (act2 δ.1 τ) = act2 (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => rationalSymplecticAction α τ) (castRat_mul ε.1 δ.1).symm

private theorem action_inv_action4 (hL : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 δ⁻¹.1 (act2 δ.1 τ) = τ := by
  rw [action_action hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : intToRat ((1 : SubFamily g).1) = 1 :=
    show (1 : MatrixFamily g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem action_action_inv2 (hL : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 δ.1 (act2 δ⁻¹.1 τ) = τ := by
  simpa using action_inv_action4 hL δ⁻¹ hτ

private theorem act_image_subset_siegel (hL : GramDeterminantBounds) (δ : SubFamily g) {S : Set (CoordinateFamily g)} (hS : S ⊆ siegelProof g) :
    act2 δ.1 '' S ⊆ siegelProof g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact action_mem2 hL δ (hS hσ)

private theorem image_inv_image3 (hL : GramDeterminantBounds) (δ : SubFamily g) {S : Set (CoordinateFamily g)} (hS : S ⊆ siegelProof g) :
    act2 δ⁻¹.1 '' (act2 δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [action_inv_action4 hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, action_inv_action4 hL δ (hS hτ)⟩

private theorem act_image_act_inv_image (hL : GramDeterminantBounds) (δ : SubFamily g) {S : Set (CoordinateFamily g)} (hS : S ⊆ siegelProof g) :
    act2 δ.1 '' (act2 δ⁻¹.1 '' S) = S := by
  simpa using image_inv_image3 hL δ⁻¹ hS

private theorem subset_of_closed3 {𝓕 : Set (CoordinateFamily g → ℂ)} {W : Set (CoordinateFamily g)} (h : Closed2 𝓕 W) :
    W ⊆ siegelProof g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem special_subset_siegel (hL : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} {S : Set (CoordinateFamily g)} (h : IsSpecialSet Γ S) :
    S ⊆ siegelProof g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact action_mem2 hL γ hτ.1

section
variable {M : ℕ} (hL : GramDeterminantBounds)
  (hA : ∀ (γ : SubFamily g) W, Closed2 (thetaForms M) W → Closed2 (thetaForms M) (act2 γ.1 '' W))
include hL hA

private theorem subvariety_image_action (δ : SubFamily g) {W : Set (CoordinateFamily g)} (hW : Subvariety2 (thetaForms M) W) :
    Subvariety2 (thetaForms M) (act2 δ.1 '' W) := by
  obtain ⟨hc, hWNonempty, hirr⟩ := hW
  refine ⟨hA δ W hc, hWNonempty.image _, fun A B hAClosed hBc hsub => ?_⟩
  have hWs := subset_of_closed3 hc
  have hcov : W ⊆ act2 δ⁻¹.1 '' A ∪ act2 δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, action_inv_action4 hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, action_inv_action4 hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ hAClosed) (hA _ _ hBc) hcov with h | h
  · left
    calc act2 δ.1 '' W ⊆ act2 δ.1 '' (act2 δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := act_image_act_inv_image hL δ (subset_of_closed3 hAClosed)
  · right
    calc act2 δ.1 '' W ⊆ act2 δ.1 '' (act2 δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := act_image_act_inv_image hL δ (subset_of_closed3 hBc)

private theorem chains_subset_act_image (δ : SubFamily g) {W : Set (CoordinateFamily g)} (hW : W ⊆ siegelProof g) :
    chains2 (thetaForms M) W ⊆ chains2 (thetaForms M) (act2 δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => act2 δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨subvariety_image_action hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ siegelProof g := fun k => (hsub k).2.trans hW
  show act2 δ.1 '' c i < act2 δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← image_inv_image3 hL δ (hs i), heq, image_inv_image3 hL δ (hs j)]

private theorem dim_image_action (δ : SubFamily g) {W : Set (CoordinateFamily g)} (hW : W ⊆ siegelProof g) :
    dim (thetaForms M) (act2 δ.1 '' W) = dim (thetaForms M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (chains_subset_act_image hL hA δ hW)
  calc chains2 (thetaForms M) (act2 δ.1 '' W)
      ⊆ chains2 (thetaForms M) (act2 δ⁻¹.1 '' (act2 δ.1 '' W)) :=
        chains_subset_act_image hL hA δ⁻¹ (act_image_subset_siegel hL δ hW)
    _ = chains2 (thetaForms M) W := by rw [image_inv_image3 hL δ hW]

private theorem dim_special_closure_invariant
    (hs : ∀ S, IsSpecialSet (diagonal_equalizer_stable g M) S → ∀ γ : SubFamily g, IsSpecialSet (diagonal_equalizer_stable g M) (act2 γ.1 '' S))
    (hl : ∀ p ∈ siegelProof g, IsLeast {S | IsSpecialSet (diagonal_equalizer_stable g M) S ∧ p ∈ S} (pointSpecialClosure M p))
    (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    dim (thetaForms M) (pointSpecialClosure M (act2 γ.1 τ)) = dim (thetaForms M) (pointSpecialClosure M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (action_mem2 hL γ hτ)
  have heq : pointSpecialClosure M (act2 γ.1 τ) = act2 γ.1 '' pointSpecialClosure M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : pointSpecialClosure M τ ⊆ act2 γ⁻¹.1 '' pointSpecialClosure M (act2 γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, action_inv_action4 hL γ hτ⟩
    calc act2 γ.1 '' pointSpecialClosure M τ ⊆ act2 γ.1 '' (act2 γ⁻¹.1 '' pointSpecialClosure M (act2 γ.1 τ)) := Set.image_mono hsub
      _ = pointSpecialClosure M (act2 γ.1 τ) := act_image_act_inv_image hL γ (special_subset_siegel hL h2.1.1)
  rw [heq, dim_image_action hL hA γ (special_subset_siegel hL h1.1.1)]

end

end Siegel2.AnalyticInputs2

open Siegel2 Siegel2.AnalyticInputs2

theorem Siegel2.AnalyticInputs2.torsion_values_of_inputs2 : Siegel2.GramDeterminantBounds → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SecondAuxIndex → Siegel2.F.HasPairedFlagTransfer → Siegel2.LevelThreeSpecialSetDescription → Siegel2.hBetaLe5 := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp hBound
  obtain ⟨-, -, -, -, hLevelAux, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, hPointSpec⟩ := hT g M 𝒯 hl
  have hPointProperty := fun q hq => (hPointSpec q hq).1
  obtain ⟨W', hW', hWMem6, hNewWRelation, hdim, hWCond⟩ := hBound
  have hWSubset2 : W' ⊆ siegelProof g := subset_of_closed3 hW'.1
  have hDimImage : dim (thetaForms M) (act2 γ⁻¹.1 '' W') = dim (thetaForms M) W' := dim_image_action hL hLevelAux γ⁻¹ hWSubset2
  refine ⟨act2 γ⁻¹.1 '' W', subvariety_image_action hL hLevelAux γ⁻¹ hW', ⟨_, hWMem6, action_inv_action4 hL γ hp⟩, ?_,
    hdim.trans_eq hDimImage.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, hvMem, rfl⟩ := hNewWRelation hτ'
    rwa [action_inv_action4 hL γ (hV hvMem)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := action_mem2 hL γ⁻¹ (hWSubset2 hτ')
    calc dim (thetaForms M) (pointSpecialClosure M (act2 γ⁻¹.1 τ')) = dim (thetaForms M) (pointSpecialClosure M τ') := by
          rw [← dim_special_closure_invariant hL hLevelAux hs hPointProperty γ hτ, action_action_inv2 hL γ (hWSubset2 hτ')]
      _ ≤ dim (thetaForms M) (pointSpecialClosure M (act2 γ.1 p)) + dim (thetaForms M) W' := hWCond τ' hτ'
      _ = dim (thetaForms M) (pointSpecialClosure M p) + dim (thetaForms M) (act2 γ⁻¹.1 '' W') := by
          rw [dim_special_closure_invariant hL hLevelAux hs hPointProperty γ hp, hDimImage]
