import RationalAbc.Membership.Basic

/-!
# Transporting both binary coordinates to the weighted point

Renaming a slot of the same depth preserves the level of every digit.
Thus the weight assigned to a monomial is unchanged if we pull back the
slot weights along the same map. The zeroth digits are preserved as
well, so the lift of a binary form commutes with the embedding.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

section Rename
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {depthIn : κ → ℕ} {K : Type} [CommRing K]
  {φ : κ → ι} (h : ∀ k, depthIn k = dep (φ k))

-- Project 11 · P.M81211 · lines 24–31
theorem map_rename_variables (k : κ) :
    WittVector.map (rename (Reindex.slotMap φ h) :
      WittCoordinatePolynomial K depthIn →ₐ[K] WittCoordinatePolynomial K dep).toRingHom
        (wittVariables p depthIn K k) = wittVariables p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, wittVariables, wittVariables, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < depthIn k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

-- Project 11 · P.M81211 · lines 43–51
omit [Fact p.Prime] in
theorem rename_mem_weightAtMost {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K depthIn}
    (hQ : Q ∈ weightAtMost p depthIn K (fun k => ω (φ k)) γ) :
    rename (Reindex.slotMap φ h) Q ∈ weightAtMost p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show indexWeight p ω _ ≤ γ
  rw [Reindex.indexWeight_mapDomain]
  exact hQ (mem_support_iff.2 hb)

end Rename

-- Project 11 · P.M65465 · lines 9–43
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

-- Identify the evaluation map with coordinate renaming along the left inclusion.
omit [Fact p.Prime] in
private theorem embed_eq_rename :
    embedTwoVariables p K r m = rename (Reindex.slotMap (Sum.inl : Fin 2 → VariableIndex r)
      (depthIn := constantDepth 2 (m + 1)) (dep := fun _ : VariableIndex r => m + 1) fun _ => rfl) :=
  Reindex.eval_reindexed (p := p) _

private theorem map_embed_variables (i : Fin 2) :
    WittVector.map (embedTwoVariables p K r m).toRingHom (wittVariables p (constantDepth 2 (m + 1)) K i) =
      wittVariables p (fun _ : VariableIndex r => m + 1) K (.inl i) := by
  rw [embed_eq_rename]
  exact map_rename_variables _ i

-- Check the two algebra homomorphisms on polynomial generators.
private theorem embed_liftForm (f : MvPolynomial (Fin 2) K) :
    embedTwoVariables p K r m (liftForm p _ K f) = liftForm p _ K (rename Sum.inl f) := by
  have key : (embedTwoVariables p K r m).comp (liftForm p (constantDepth 2 (m + 1)) K) =
      (liftForm p (fun _ : VariableIndex r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, liftForm, liftForm, aeval_X, aeval_X, map_pow,
      ← map_embed_variables p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem embed_mem_weightAtMost (τ : VariableIndex r → ℝ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
    (hP : P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ) : embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ := by
  rw [embed_eq_rename]
  exact rename_mem_weightAtMost (ω := τ) _ hP

end

theorem weight_transfer : WeightTransferSpec := fun p _ K _ r m =>
  ⟨embed_mem_weightAtMost p K r m, embed_liftForm p K r m⟩

end RationalAbcReading.Membership
