/- Reading edition
Assembles rational-image and canonical height inputs at level three times the congruence
level to produce separating automorphic coordinates whose ratios at special points are
algebraic.
-/

import P.PureShimura.A.AlgebraicRatioEmbeddingStatement
import P.PureShimura.P.ProductPolynomialProjectiveMatching

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.Encoding3
open Set PureShimura2.HasLocalProductExpansion

theorem embed2 : UniformizationReduction := fun v cone lojasiewicz_on_compact hConeCond ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.level2 (3 * M) ≤ D.level2 N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨isAut_unipotent_real v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.level2 1, ((D.level2 (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.finiteIndex D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := curve_point_gives_solution v.lv v.ho v.nu cone lojasiewicz_on_compact ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => mem_level_one_of_isAut v.lv (isAut_unipotent_real v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨algebraicUpToScalar_theta v.a2 v.hSpecialDensity hConeCond _ three_pos dvd_rfl h, algebraicUpToScalar_theta v.a2 v.hSpecialDensity hConeCond _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => isSpecialPoint_arithmeticAction v.lv v.overflow_le_bucket_capacity v.map_arithmeticAction2 v.hSpecialDensity (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨mem_of_bounded_weight v.nu (T.coordForm i).1 (T.coordForm i).2.2, (T.coordForm i).2.1⟩, T.ne, T.sep⟩, fun i => (T.coordForm i).2.2,
    fun y h => (T.alg y h).isAlgebraic_ratio⟩
end PureShimura2.FiniteCoords.Encoding3
