/- Reading edition
Combines balanced factorizations, numerical estimates, extended coordinate and relation
bounds, and stage hypotheses to establish the reduction for the enlarged system.
-/

import P.NumberFields.B.BalancedFactorizationStatements
import P.NumberFields.W.WittFactorExtensionVanishingCriteria
import P.NumberFields.E.ExtendedSystemBoundStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

private theorem map_extended_point {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (extendedPoint4 z U V l)) = extendedPoint4 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_extended_relation_polys {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extendedRelations4 ρ u m i)) = extendedRelations4 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extendedRelations4, map_rename]
  · simp [extendedRelations4]

private theorem is_unit_of_prod_is_unit {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem reduction_of_factorization_and_bounds (hP : BoundedFactorization2) (hN : FactorizationParameterBounds) (hSizeAux5 : ExtendedPointHeightBounds) (hSl : ExtendedRelationBounds2)
    (hSt : ExtendedStageAndNormBounds) (hK : FactorExtensionVanishingDescent) : balancedToNonzeroVanishingReduction := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hIndexJ
  intro z ρ u g τ γ M hz hρ hu hM hLeJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJNonneg, hPhiAux2, hB', hKLe4, hDerived2⟩ := hN F B k J hk hIndexJ
  have hPick : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 (z (u j)) ≤ logNorm2 U ∧
      logHouse U ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧ logHouse V ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse m ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 m ≤ Real.log (9 * balanceConstant F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m hPointwiseSpec using hPick
  have hkBound2 : k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hThreeKLe : 3 * k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hCardIota : Fintype.card (ExtendedVariable ι s) ≤ extendedDegreeBound2 k := by
    simp only [ExtendedVariable, Fintype.card_sum, Fintype.card_fin]
    omega
  have hIndexCardLe : Fintype.card (ExtendedRelation κ s) ≤ extendedDegreeBound2 k := by
    simp only [ExtendedRelation, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
    unfold rescaledRuleBound extendedDegreeBound2
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hAtomCount2 := hSizeAux5 F ι s J z u τ U V hJNonneg hDerived2 hz fun j => ⟨(hPointwiseSpec j).2.2.2.2.1, (hPointwiseSpec j).2.2.2.2.2.1⟩
  have hsAux7 := hSl F ι κ s k (rescaledRuleBound B k) (B (extendedDegreeBound2 k)) J z ρ u U V m hk hQ hJNonneg hρ fun j =>
    ⟨(hPointwiseSpec j).1, (mul_le_mul_of_nonneg_left (hPointwiseSpec j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hStageBound2⟩ := hSt F ι s k J z u g γ M U V m hk hs hJNonneg hKLe4
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hLeJ
    fun j => ⟨(hPointwiseSpec j).2.1, (hPointwiseSpec j).2.2.1, (hPointwiseSpec j).2.2.2.1, (hPointwiseSpec j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hVanish2⟩ := hB F (ExtendedVariable ι s) (ExtendedRelation κ s) n s (extendedDegreeBound2 k) (2 * J) hCardIota hIndexCardLe hn
    (hnk.trans hkBound2) (hs.trans hkBound2) hPhiAux2 (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hAtomCount2 hsAux7 hst hM' hStageBound2
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hkBound2 hkp, ?_⟩
  rw [map_extended_point, map_extended_relation_polys] at hVanish2
  refine hK p ι κ n s k (extendedDegreeBound2 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hThreeKLe ?_ (fun j hj => (hu j hj).1) hVanish2
  have hProdBound : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_of_prod_is_unit _ hProdBound

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
