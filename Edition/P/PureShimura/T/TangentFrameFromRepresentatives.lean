/- Reading edition
Combines torsion bounds, place existence, unipotent growth, domain transfer and bounded
representatives for a scheme to derive its tangent frame condition, assuming the cyclic
and reduction hypotheses hold.
-/

import P.PureShimura.C.CyclotomicActionAtSpecialPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.A
open Matrix Complex PadicInt
open Transfer4 (RulePiece)

theorem tangent_frame_of_bounded_representatives (hBase76 : GaloisFixedFieldDescent) (tor : H.ConditionalRationalTorsionBound) (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (good : hasTranslationInvariantSize.unipotentGrowth) (hAux67 : PadicComparisonExists) (main_of_countable_algebraicClosure : universeConstructionInputs) (sigma_equivariant : transferAcrossDomain) (S : Scheme2)
    (cyc : G.cyclotomicActionAtSpecialPoints S) (hSelection2 : LatticeModel.hasUniformReductionData S) (con : boundedRepresentatives S) : TangentFrameCondition S := fun D hD y k hBounds r hRPos => by
  obtain ⟨g, c, ζ, z, hSelection2⟩ := hSelection2 D hD
  obtain ⟨c', ζ', z', con⟩ := con D hD
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D hD g.𝔱 _ ⟨g.hundred_le_lam.1, fun b => (g.hundred_le_lam.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.ad_mul_vec_antisymm, neg_eq_zero])⟩
  have le : D.partner D.y₀ ≤ g.𝔱 := sInf_le g.hundred_le_lam.1.2
  have cm : D.IsSpecialPoint D.y₀ := ⟨g.hundred_le_lam.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.hundred_le_lam.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, hKOneSpec, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, hKOneLeK, hKPrimeLe2⟩ : ∃ K : Top.TriBits, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@hKOneLeK _) (@hKOneLeK _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, hNPos, hNSpec⟩ := (good D (S.C D)).1 k y hBounds
  haveI := hBounds.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := instCharPResidue (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have hundred_le_lam : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have hZetaPairMemSup : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hKZeroLeSup : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hKLeSup : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := hSelection2 p v (by omega) one.1 (fx _ (hZetaPairMemSup _ (.inl rfl)))
  obtain ⟨u, hUEq, hUSpec⟩ := main_of_countable_algebraicClosure.1 p e.toLoc
  have hPowerOfTwoConstraints : ValuationCompatible u e.w := fun x => by rw [hUEq]; exact e.hMemIff14 x
  have hSupMemRange : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    pieceRange hBase76 u (by omega) (by rw [hUEq]; exact one.2 a ha)
  have hSupMemK : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := hSupMemRange a ha; exact (u.hj b).1
  obtain ⟨sigma, hSigmaSpec⟩ := hAux67 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (sigma_equivariant D (S.C D) p sigma hSigmaSpec).1 u y ⟨hBounds.1, hSupMemK _ (l1 hBounds.2.2.1), fun i j => hSupMemK _ (l1 (hBounds.2.2.2 i j))⟩
  obtain ⟨thetaZero, t₀, -⟩ := (sigma_equivariant D (S.C D) p sigma hSigmaSpec).1 u _ ⟨h₀.1, hSupMemK _ (hKZeroLeSup h₀.2.2.1), fun i j => hSupMemK _ (hKZeroLeSup (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : SquareMatrix D.n ℤ_[p]), IsCyclotomicCharacter2 σ z → CombinedMaskIndex (S.C D) σ D.y₀ D.y₀ a → (cartan_form_lie_y a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.bracket2 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (hUEq ▸ one.mono (hKPrimeLe2.trans hKLeSup)) σ h z a c m⟩
  have e₀ : thetaZero = (-ε) • I • permutationTags D.y₀ := by
    obtain ⟨-, ρ, mk, shifted_power_root_bound, a⟩ := t₀
    obtain ⟨p1, p2, hNegFirst, hNegSecond, hCommonConsequence⟩ := consequence_of_common_and_shared h₀.1
    have f := fun σ h => cyc σ h _ _ (cyclotomic_character_spec σ) (mk σ h)
    have m1 := fun i j => hSupMemRange _ (hKLeSup (hK i j).1)
    have hEntryMem := fun i j => hSupMemRange _ (hKLeSup (hK i j).2)
    have hEpsBound := wt hSigmaSpec u shifted_power_root_bound _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have hNegEpsBound := wt hSigmaSpec u shifted_power_root_bound _ (-ε) hEntryMem fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, hNegFirst, hNegSecond, mul_one]; module
    have hZeroBound := wt hSigmaSpec u shifted_power_root_bound (1 - D.bracket2 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (hEntryMem i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, hNegFirst, hNegSecond, mul_one, one_mul, zpow_zero]; module
    apply L.ad_injective (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul, L.ad_smul]
    rw [sub_mul, sub_mul, one_mul, hEpsBound, hNegEpsBound] at hZeroBound
    show _ = _ • I • D.complexAdjoint D.y₀
    rw [← hCommonConsequence]; push_cast at hZeroBound ⊢
    linear_combination (norm := module) hZeroBound
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w sigma Q _ y thetaZero θ (by omega) (by rw [hUEq]; exact one.1) (hSupMemRange _ (hZetaPairMemSup _ (.inr rfl))) hPowerOfTwoConstraints hSigmaSpec q ⟨i, ch⟩
      (hgIntegrable hPowerOfTwoConstraints (by rw [hUEq]; exact hNSpec p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, shifted_power_root_bound, a⟩ := t
    obtain ⟨x, x1, hXSpec⟩ := LatticeModel.exists_algebraic_fixing_generator k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact hSigmaSpec.loc u {x} ρ Q ⟨curve_valuation_ratio_cases u x1, shifted_power_root_bound.2.1, fun σ h τ h' => shifted_power_root_bound.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, b1, b2⟩ := shifted_power_root_bound.2.2.2 η h; ⟨b, b1, fun σ h => b2 σ (s h)⟩⟩
      fun σ h => v σ _ (hXSpec σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura2.AdicBranch.A
