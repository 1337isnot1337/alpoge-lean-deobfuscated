/- Reading edition
Given RemovePositiveLevelCoordinate and a final step, proves reduceToLevelZero for
(r*m)!*e^(r*m) ≤ p. Removing the r*m positive-level Witt coordinates by maximal level
preserves downward closure, raising derivative weight to 2*r*m*δ then (2*r*m+1)*δ.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private def positiveLevelCoordEquiv (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constantDepth] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constantDepth]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hLevelNeZero⟩ := v
    have h₂ : j ≠ 0 := hLevelNeZero
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_positive_level_coords (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (positiveLevelCoordEquiv r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem lowest_coords_downward_closed (r m : ℕ) : IsLevelDownwardClosed {v : CoordIndex (constantDepth r (m +
    1)) | v.1.2 = 0} := by
  intro v hvLowest u _ hu
  simp only [Set.mem_ofPred_eq] at hvLowest ⊢
  omega

private theorem downward_closed_remove_max_level {r m : ℕ} {S : Set (CoordIndex (constantDepth r (m + 1)))} (hS :
    IsLevelDownwardClosed S) {y : CoordIndex (constantDepth r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : IsLevelDownwardClosed (S \ {y}) := by
  intro v hvAfterRemoval u hu₁ hu₂
  refine ⟨hS v hvAfterRemoval.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hvAfterRemoval.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hvAfterRemoval.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem eliminate_remaining_higher_coords (hRemoveCoord : RemovePositiveLevelCoordinate) (p :
    ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : CoordPolynomial K (constantDepth r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weightAtMost p _ K 1 γ) (hδ : 0 < δ)
    (hDeltaLeGamma : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (CoordIndex (constantDepth r (m + 1)))) (c : ℝ), IsLevelDownwardClosed S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → HasSupportedNonzero (derivativeIdeal p c Q) S →
      HasSupportedNonzero (derivativeIdeal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hSupported
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hSupported
  | succ n ih =>
    intro S c hS hsub hn hc hSupported
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hRestNonempty : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hRestNonempty)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hHeightLeY : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hvHigher =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hvHigher)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hDropApplied := hRemoveCoord p K r m S y Q c γ δ e hS hy0 hγ hδ hDeltaLeGamma he hpk hSupported
    have hCardCompl := Set.ncard_add_ncard_compl S
    have hCardComplErase := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hCardPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (downward_closed_remove_max_level hS hy0 hHeightLeY)
      (fun v hvLowest => ⟨hsub hvLowest, by rintro rfl; exact hy0 hvLowest⟩) hn' (by omega) hDropApplied
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem reduceToLevelZero : BasePowerOfCoordinateRemoval := by
  intro hInd hRemoveCoord p _ K _ _ _ r m Q γ δ e hQ hγ hδ hDeltaLeGamma he hp
  have hstart : HasSupportedNonzero (derivativeIdeal p 0 Q) (Set.univ : Set (CoordIndex (constantDepth r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [indexWeight], by rw [D_zero]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hSupported := eliminate_remaining_higher_coords hRemoveCoord p K r m Q γ δ e hγ hδ hDeltaLeGamma he hp (r *
      m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_positive_level_coords]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hEst⟩ :=
    hInd p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (lowest_coords_downward_closed r m) hγ hδ hDeltaLeGamma he hSupported
  rw [ncard_positive_level_coords] at hEst
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hEst⟩

end ArithmeticCore.PolynomialElimination
