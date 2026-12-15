/- Reading edition
Shows that centered projective line indicators form a projective triple extension and uses
independence to establish step cancellation for filtrations mapped into the doubled space.
-/

module

public import P.PrimeCoordinates.P.ProjectiveLinesInTheDoubledSpace
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_coe (a : ZMod p) : embed2 (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_zero : embed2 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [projective_embedding_coe, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [projective_embedding_coe, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev threeBranchMatrices (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem standardTriple_eq_map : threeBranchMatrices K = (threeBranchMatrices (ZMod p)).map (embed2 p) := by
  classical
  rw [threeBranchMatrices, threeBranchMatrices, Finset.map_insert, Finset.map_insert, Finset.map_singleton, projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty]

theorem card_prime_projective_line (K : Type) [Field K] : (threeBranchMatrices K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem projectiveTripleExtension_inv_pow {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (i : ℕ) :
    IsProjectiveTripleExtension p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  of_equiv2 s s' h := smul_box_eq_zero (hL.of_equiv2 s s' h) _
  hPreservesExtremal s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := supportFiberLimit_prime_smul p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (embed2 p s) (threeBranchMatrices (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (frobenius_fixes_prime_points p i s).1, ← standardTriple_eq_map] at h
    rw [← hL.hPreservesExtremal s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem triple_indicator_step_one_eq_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (supportFiberLimit p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → TriBits M := fun v => if v = (1 : K) then 0 else Filtration2.indicator2 (Λ v)
  have drop : supportFiberLimit p (threeBranchMatrices K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← supportFiberLimit_pair p z s (by simp)]
    exact supportFiberLimit_subset_zero p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (supportFiberLimit_step_mono p (threeBranchMatrices K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, Filtration2.step_indicator_one, Filtration2.step_indicator_of_nonpos] using Filtration2.inf_step_le_box_step_add (z (0 : K)) (z .infty) 1 0
    · simpa [z, Filtration2.step_indicator_one, Filtration2.step_indicator_of_nonpos] using Filtration2.inf_step_le_box_step_add (z (0 : K)) (z .infty) 0 1
  · by_cases hWitness : v = (1 : K)
    · simp only [z, hWitness, ite_true, Filtration2.zero_step, Filtration2.step_indicator]
      split_ifs <;> simp
    · simp [z, hWitness]

variable (hM : M.mass2 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem lineFamily_triple_eq_translate (s : OnePoint K) :
    supportFiberLimit p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (joinedRays M v)) s = (Filtration2.indicator2 (joinedRays M s)).translate2 1 := by
  have sup : joinedRays M (0 : K) ⊔ joinedRays M .infty = ⊤ := CompleteValuedLattice.eq_top_of_total_le <| by
    have := dim_sup_add_dim_inf (joinedRays M (0 : K)) (joinedRays M .infty)
    rw [lineFamily_inf_eq_bot (by simp), dim_bot, dim_lineFamily hM, dim_lineFamily hM] at this
    change (importedPlaneHeightTheorem M).mass2 ≤ size2 _
    rw [mass_doubled hM]
    linarith
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_).symm
  · rw [Filtration2.step_translate, Filtration2.step_indicator]
    split_ifs with h₁ h₂
    · exact (triple_indicator_step_one_eq_top p sup s).ge.trans (Filtration2.anti _ (by linarith))
    · refine (eval_le_supportFiberLimit_step p (threeBranchMatrices K) (joinedRays M) (fun _ _ => le_rfl) s).trans (Filtration2.anti _ ?_)
      rw [card_prime_projective_line]
      push_cast
      linarith
    · exact bot_le
  · have : AuxiliaryTheory.mass2 ((importedPlaneHeightTheorem M).Sub Unit) = 1 := mass_doubled hM
    simp only [firstMoment_supportFiberLimit, Filtration2.degree_translate, Filtration2.degree_indicator, val_eq_dim, dim_lineFamily hM, this, Finset.sum_const, card_prime_projective_line]
    norm_num

omit hM in
def shiftOverlap (M : FiniteRankModel.{0} K) (s : OnePoint K) : TriBits (importedPlaneHeightTheorem M) := cellsFromWires (joinedRays M s)

omit [IsAlgClosed K] in
theorem opposite_centered_lines {s s' : OnePoint K} (h : s ≠ s') : Filtration2.IsOpposite (shiftOverlap M s) (shiftOverlap M s') :=
  opposite_centeredIndicators (L := UnitSubobject (importedPlaneHeightTheorem M)) (mass_doubled hM) (dim_lineFamily hM s) (dim_lineFamily hM s') (lineFamily_inf_eq_bot h)

theorem centered_lines_triple_extension : IsProjectiveTripleExtension p (shiftOverlap M) where
  of_equiv2 s s' h := opposite_centered_lines hM ((embed2 p).injective.ne h)
  hPreservesExtremal s := by
    refine (supportFiberLimit_translate p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (joinedRays M v)) (embed2 p s) fun _ => -(1 / 2)).trans ?_
    rw [lineFamily_triple_eq_translate p hM, Filtration2.translate2_translate2, Finset.sum_const, card_prime_projective_line, shiftOverlap, cellsFromWires]
    norm_num

omit [IsAlgClosed K] in
theorem indep_map_centered_line_steps : Indep (Set.range ((doublingHom M).app Unit)) {U | ∃ s a, U = (shiftOverlap M s).step a} := by
  refine indep_doublingHom_of_invariant hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [shiftOverlap, step_centeredIndicator]
  split_ifs
  · exact fun _ _ => trivial
  · exact lineFamily_invariant_compLeft f s
  · exact (Generated.bot (𝒰 := ∅) Unit).bounded_images_form_sublattice (by simp)

omit [IsAlgClosed K] in
theorem centered_lines_cancel_map (s s' : OnePoint K) (x : TriBits M) :
    Filtration2.CancelsOnSteps (shiftOverlap M s) (shiftOverlap M s') (mapFiltration (doublingHom M) dim_doublingHom x) := fun a => by
  have meet : ∀ s, val (L := (importedPlaneHeightTheorem M).Sub Unit) ((doublingHom M).app Unit (x.step a) ⊓ joinedRays M s) =
      val (L := (importedPlaneHeightTheorem M).Sub Unit) ((doublingHom M).app Unit (x.step a)) / 2 := fun s => by
    have := dim_inf_eq_mul_of_indep (indep_map_centered_line_steps hM) ⟨x.step a, rfl⟩ (T := joinedRays M s) ⟨s, 0, by simp [shiftOverlap, step_centeredIndicator]⟩
    rw [val_eq_dim, val_eq_dim, this, dim_lineFamily hM]
    ring
  exact cellSplit_of_half_intersections (meet s) (meet s')
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
