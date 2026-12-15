/- Reading edition
Shows that points fixed by the stabilizer are closed under the box sum ⊞2. Over a list
such fixed sums make the Gram pairing additive, and the Gram pairing of a cone with a
negated block is bounded below by minus the total mass.
-/

module
public import P.AuxiliaryBounds.L.LayeredSumThresholdSplitting
public import P.AuxiliaryBounds.I.IndependentRefinementOfDeterminedVariables
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem fixedByStabilizer_add {Γ : Type} {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box2, hx g hg, hy g hg]

theorem foldr_add_fixed_and_gram_sum {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (hDataZ : Uniform2 Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, Invariant2 Z (u i)) :
    Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      pairing2 (partitionValue W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => pairing2 (partitionValue W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => action_zero g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨fixedByStabilizer_add hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [gram_box_add hDataZ hi h₁, h₂]

theorem neg_mass_sum_le_gram_cone (hA : ∀ α, IsDecreasingProfile n (A α)) (hF : Uniform2 F) (B : SignedDigitExpansion) :
    -(∑ α, mass2 p n (A α)) ≤ pairing2 (coneSum2 S n A F) (B.neg2 W) := by
  classical
  have hFNondeg : ∀ α, Uniform2 fun ω => F ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.rename2 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := DigitPartitions.expansion_union_split B.g hd
  have hneg : B.neg2 W = (⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W :=
    (hsplit.top_and_neg_decomposition (W := W)).2.2
  have step₁ : pairing2 (coneSum2 S n A F) ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) +
      pairing2 (coneSum2 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W) ≤ pairing2 (coneSum2 S n A F) (B.neg2 W) := by
    rw [hneg]
    exact inner_box_left_of_compatible _ _ _
  have hloc : Loc (rename2 B.g (restrictTo (K \ B.I))) := (loc_restrict _).rename2 B.g
  have hDiffTop : FixedByFiniteCoordStabilizer ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) := by
    rw [SignedDigitExpansion.decomposition_eq, smul_partitionElement B.g (loc_restrict _)]
    exact (partitionElement_fixedByStabilizer hloc).fixed_by_finite_coord_stabilizer hloc
  have step₂ : 0 ≤ pairing2 (coneSum2 S n A F) ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) := by
    rw [inner_comm]
    refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [inner_comm]
    exact gram_layered_digit_sum_nonneg S (hA α) (hFNondeg α) hDiffTop
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).Is (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := by
    have h₀ : (SignedDigitExpansion.copySupport (B.I ∪ (K \ B.I))).Is (restrictTo (B.I ∪ (K \ B.I))) :=
      Locality.copySupport_is_iff_ker_eq_agreeOn.2 (ker_restrict _)
    simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport] using Locality.is_move h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : SampleDomain, restrictTo (B.I ∪ (K \ B.I)) ν = restrictTo (B.I ∪ (K \ B.I)) ν' →
      rename2 B.g⁻¹ F ν = rename2 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hRestrictKEq : restrictTo K ν = restrictTo K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_extend_restrict hK ν, ← apply_extend_restrict hK ν', hRestrictKEq]
  have hFDeterminedByUnion : determinedBy F (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = rename2 B.g (rename2 B.g⁻¹ F) ω := by rw [rename_rename_inv]
      _ = rename2 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = rename2 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = rename2 B.g (rename2 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [rename_rename_inv]
  have hUnionProp : (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).On2 (coneSum2 S n A F) :=
    ((cone_sum_fixed_by_stabilizer S hA hF).mono hFDeterminedByUnion).on hIs.ge
  have hGramSum : pairing2 (coneSum2 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).top W) +
      pairing2 (coneSum2 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W) = 0 :=
    ((SignedDigitExpansion.of_equiv2 (W := W) _).compatible_iff_inner_add_eq_zero _).1 (SignedDigitExpansion.cancelsOnSteps_of_on hUnionProp)
  have hRenamedUnionNondeg : Uniform2 (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := (coordinate_restriction_nondegenerate _).rename2 B.g
  have hFDetBy : ∀ α, determinedBy (fun ω => F ω α) (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (hFDeterminedByUnion ω ω' h) α
  have hGramEachEq : ∀ α, pairing2 (partitionValue W (rename2 B.g (restrictTo (B.I ∪ (K \ B.I))))) (layeredDigitSum S n (A α) fun ω => F ω α) =
      mass2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := exists_independent_refinement hRenamedUnionNondeg (hFNondeg α) (hFDetBy α)
    rw [partitionElement_eq_of_refines h₂ h₁]
    exact gram_indep_pair_layered_sum_eq_mass S (hA α) (hFNondeg α) hind
  have hGramTopEq : pairing2 (coneSum2 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).top W) = ∑ α, mass2 p n (A α) := by
    rw [hIs.top, inner_comm]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, Invariant2 (rename2 B.g (restrictTo (B.I ∪ (K \ B.I))))
        (layeredDigitSum S n (A α) fun ω => F ω α) :=
      fun α _ => ((equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hFNondeg α)).mono (hFDetBy α)
    have h := (foldr_add_fixed_and_gram_sum hRenamedUnionNondeg (fun α => layeredDigitSum S n (A α) fun ω => F ω α) _ hfix).2
    show pairing2 _ (coneSum Finset.univ fun α => layeredDigitSum S n (A α) fun ω => F ω α) = _
    rw [coneSum, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => hGramEachEq α
  linarith

end ZeroEstimates.Cone
