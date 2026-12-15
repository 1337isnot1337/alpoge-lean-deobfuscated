/- Reading edition
Uses a common number field for the coordinates and the normalized logarithmic height
formula to derive a height comparison.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.H.HeightComparisonByPlaces
set_option autoImplicit false

theorem CanonicalHeights2.P.size2 (he : CanonicalHeights2.HeightNormalization) : CanonicalHeights2.LocalToGlobalHeightBound := by
  intro ι κ μ _ _ _ x y z Δ a b C hx hy hz C0 h
  obtain ⟨F, _, hF⟩ := CanonicalHeights2.P.Northcott2.exists_numberField_containing_finite_set (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F CanonicalHeights2.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F CanonicalHeights2.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F CanonicalHeights2.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F CanonicalHeights2.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact CanonicalHeights2.P.Northcott2.normalized_logHeight_le_of_local_bounds (L := CanonicalHeights2.Q) x a b C (fun e => hx (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
