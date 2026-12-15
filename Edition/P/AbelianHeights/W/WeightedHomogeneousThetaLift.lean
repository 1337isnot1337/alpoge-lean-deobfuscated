/- Reading edition
Shows homogeneous polynomials in theta coordinates stay weighted homogeneous after
renaming into an enlarged variable set, with matching evaluations, and transfers vanishing
relations accordingly.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private theorem rename_inl_weighted_homogeneous {g M k : ℕ}
    {G : MvPolynomial (ThetaCharacteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : ThetaCharacteristic g M → ThetaCharacteristic g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (thetaFrameWeight g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • thetaFrameWeight g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [thetaFrameWeight] using h

private theorem aeval_sum_elim_rename_inl {g M : ℕ} (G : MvPolynomial (ThetaCharacteristic g M) ℂ)
    (u : ThetaCharacteristic g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem weighted_theta_relation_lift : homogeneousVanishingReduction := by
  intro hV g M hM hMCondition L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM hMCondition L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (rename_inl_weighted_homogeneous hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aeval_sum_elim_rename_inl]; exact hs τ hτ⟩) τ hτ
  rwa [thetaFrameCoordinates, aeval_sum_elim_rename_inl] at key

end ArithmeticCore.AbelianHeights2
