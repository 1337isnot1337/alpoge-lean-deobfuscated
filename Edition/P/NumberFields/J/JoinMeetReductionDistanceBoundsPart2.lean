/- Reading edition
Identifies the addition map defect with the local join defect quantity, equates reduction
distances for joins and meets, and bounds their finite sums over Witt lifts.
-/

import P.NumberFields.L.LocalJoinAndMeetDefectConditionPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace JoinMeetReductionDistanceBounds

theorem cast_fromCols_right_one (K : Type) [CommRing K] :
    intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem extendedLocalDefect_ne_top (A : LocalExpansionData) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.Generated U) (h' : A.Generated U') :
    A.B.localMapDefect P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') (SubmoduleModel.Generated.blockSum h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem addition_map_defect_eq_join_rel (A : LocalExpansionData) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localMapDefect P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') =
      (A.B.pl P).T.rel (A.B.placeImage P (U ⊔ U')) (A.B.placeImage P U ⊔ A.B.placeImage P U') := by
  rw [ArithmeticModel2.localMapDefect, cast_fromCols_right_one, SubmoduleModel.Sub.map_blockSum_fromCols, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols]
  simp only [SubmoduleModel.Sub.map_one2]

theorem join_reduction_dist_eq_rel_to_real (A : LocalExpansionData) (P : A.pairConsistencyIndicator) (U U' : A.M.Sub Unit) :
    ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U') =
      ((A.upper_companion P).M.rel (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U')).toReal := by
  have le : A.reduce2 P U ⊔ A.reduce2 P U' ≤ A.reduce2 P (U ⊔ U') := (A.reduce2 P).mono.le_map_sup U U'
  rw [FiniteRankModel.valDist_of_le le, FiniteRankModel.rel_toReal_eq_dim_sub le]

theorem meet_reduction_dist_eq_join_dist (A : LocalExpansionData) (P : A.pairConsistencyIndicator) (U U' : A.M.Sub Unit) :
    ValuedLattice.dist2 (A.reduce2 P (U ⊓ U')) (A.reduce2 P U ⊓ A.reduce2 P U') =
      ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U') := by
  have le₁ : A.reduce2 P U ⊔ A.reduce2 P U' ≤ A.reduce2 P (U ⊔ U') := (A.reduce2 P).mono.le_map_sup U U'
  have le₂ : A.reduce2 P (U ⊓ U') ≤ A.reduce2 P U ⊓ A.reduce2 P U' := (A.reduce2 P).mono.map_inf_le U U'
  rw [ValuedLattice.valDist_comm, FiniteRankModel.valDist_of_le le₁, FiniteRankModel.valDist_of_le le₂]
  have above := ValuedLattice.val_sup_add_val_inf2 U U'
  have below := ValuedLattice.val_sup_add_val_inf2 (A.reduce2 P U) (A.reduce2 P U')
  simp only [FiniteRankModel.val_eq_dim, A.dim_red] at above below ⊢
  linarith

theorem val_sum_le_log_card (A : LocalExpansionData) {U U' : A.M.Sub Unit} (h : A.Generated U) (h' : A.Generated U') (P : Nat.Primes)
    (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)) :
    ∑ τ ∈ s, ValuedLattice.dist2 (A.reduce2 ⟨P, τ⟩ (U ⊔ U')) (A.reduce2 ⟨P, τ⟩ U ⊔ A.reduce2 ⟨P, τ⟩ U') ≤ A.dim * A.B.localJoinDefect P U U' := by
  have bound := A.B.red_shift_bounds P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U')
  have fin := extendedLocalDefect_ne_top A P h h'
  rw [← ArithmeticModel2.localMapDefect] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteRankModel.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    addition_map_defect_eq_join_rel] at real
  simp only [cast_fromCols_right_one, SubmoduleModel.Sub.map_blockSum_fromCols, A.B.red_add, SubmoduleModel.Sub.map_one2] at real
  rw [Finset.sum_congr rfl fun τ _ => join_reduction_dist_eq_rel_to_real A ⟨P, τ⟩ U U']
  exact real

end JoinMeetReductionDistanceBounds

open JoinMeetReductionDistanceBounds in
theorem join_meet_reduction_distance_bounds : JoinMeetReductionDistanceBounds := by
  intro A U U' h h'
  have sup : A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U')) (fun ℓ => A.B.localJoinDefect ℓ U U') :=
    ⟨fun P => by simp only [join_reduction_dist_eq_rel_to_real]; exact ENNReal.toReal_nonneg, val_sum_le_log_card A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [meet_reduction_dist_eq_join_dist] using sup

end ArithmeticCore.NumberFields.BoxEstimates.Box
