/- Reading edition
Shows the scalar extension of a rational Lie representation is injective, writes every
image in a four-part block form with linear rules, and computes brackets and graded pieces
in these block coordinates.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.S.SymplecticRepresentationOfGrading

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (MatrixFamily IsInfinitesimallySymplectic)
open MixedShimura2 (toSubmodule2 scaledBoxBudget low LieBlockAlgebraStatement IsPowerProductForm ReducedFourVertexData)
variable {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : MatrixFamily g K} {v v' : IsPowerProductForm g r K} {S S' : ReducedFourVertexData r K} {x y : Vec2 n K}

theorem extended_representation_eq_sum (x : Vec2 n K) : growthRate ρ K x = ∑ i, x i • hqMem3 K (ρ (Pi.single i 1)) := rfl
theorem rep_rat_eq (x : Vec2 n ℚ) : growthRate ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (extended_representation_eq_sum x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem rep_map_linear_functional (φ : K →ₗ[ℚ] ℚ) (x : Vec2 n K) : (growthRate ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← rep_rat_eq, extended_representation_eq_sum, extended_representation_eq_sum]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => map_dual_smul_ratCast φ _ _)
theorem map_extended_representation (f : K →+* K') (x : Vec2 n K) : (growthRate ρ K x).map f = growthRate ρ K' (f ∘ x) := by ext; simp [extended_representation_eq_sum, hqMem3, Matrix.sum_apply]
theorem rep_ratCast_eq (x : Vec2 n ℚ) : growthRate ρ K (splitting_map K x) = hqMem3 K (ρ x) := (map_extended_representation (Rat.castHom K) x).symm.trans (by rw [rep_rat_eq]; rfl)
theorem symplectic_iff_rational_functionals {G : ℕ} {A : MatrixFamily G K} : IsInfinitesimallySymplectic A ↔ ∀ φ : K →ₗ[ℚ] ℚ, IsInfinitesimallySymplectic (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = hqMem3 K (J (Fin G) ℚ) from (map_symplecticJ (Rat.castHom K)).symm, map_rat_matrix_mul, map_dual_mul_ratCast]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => matrix_ext_of_map_dual_eq fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem exists_representation_and_projection {G : ℕ} : IsInfinitesimallySymplectic (0 : MatrixFamily G K) := by simp [IsInfinitesimallySymplectic]
theorem blocks_corner_entry (i j) : toSubmodule2 c a v S (MixedShimura2.e3 g r (.inr (.inl i))) (MixedShimura2.e3 g r (.inr (.inr j))) = S i j := by simp [toSubmodule2, MixedShimura2.matrixBlock]
variable (M : LieBlockAlgebraStatement)
include M
theorem blocks_eq_iff : toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem upper_left_blocks : MixedShimura2.castBlock (toSubmodule2 c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem blocks_add : toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem blocks_zero : toSubmodule2 (0 : K) (0 : MatrixFamily g K) (0 : IsPowerProductForm g r K) 0 = 0 := by simpa using blocks_add (c := (0 : K)) (c' := 0) (a := (0 : MatrixFamily g K)) (a' := 0) (v := (0 : IsPowerProductForm g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem blocks_smul (t : K) : t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
  simpa [blocks_zero M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem blocks_neg : -toSubmodule2 c a v S = toSubmodule2 (-c) (-a) (-v) (-S) := by simpa using blocks_smul (c := c) (a := a) (v := v) (S := S) M (-1)
namespace RepresentationData
variable (P : RepresentationData 𝔲 D ρ)
include P
omit M in
theorem rep_injective : Function.Injective (growthRate ρ K) := (injective_iff_map_eq_zero _).2 fun x h => eq_zero_of_dual_comp fun φ =>
  P.inj (by rw [← rep_map_linear_functional, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : Vec2 n K) : ∃ c a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ growthRate ρ K x = toSubmodule2 c a v S := by
  choose t ht using fun i => ((P.mem_range_ev_iff_is_symm _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨symplectic_iff_rational_functionals.2 fun φ => rep_map_linear_functional φ x ▸ ((P.mem_range_ev_iff_is_symm _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, hqMem3 K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, hqMem3, e, -Rat.cast_inj] using this
  rw [extended_representation_eq_sum, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem jet_block_map_eq_top (c : K) (h : IsInfinitesimallySymplectic a) (v : IsPowerProductForm g r K) (h' : S.IsSymm) : ∃ x, growthRate ρ K x = toSubmodule2 c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize toSubmodule2 c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • splitting_map K (Λ (single i j 1)), matrix_ext_of_map_dual_eq fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.mem_range_ev_iff_is_symm (A.map φ)).1 ⟨symplectic_iff_rational_functionals.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [rep_map_linear_functional, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, splitting_map, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem rep_bracket2 (x y : Vec2 n K) : growthRate ρ K (ad D.L K x *ᵥ y) = growthRate ρ K x * growthRate ρ K y - growthRate ρ K y * growthRate ρ K x := by
  have : ∀ u, growthRate ρ K (ad D.L K (splitting_map K u) *ᵥ y) = growthRate ρ K (splitting_map K u) * growthRate ρ K y - growthRate ρ K y * growthRate ρ K (splitting_map K u) := fun u =>
    matrix_ext_of_map_dual_eq fun φ => by
      rw [rep_map_linear_functional, Matrix.map_sub _ φ.map_sub, rep_ratCast_eq, map_rat_matrix_mul, map_dual_mul_ratCast, rep_map_linear_functional, ← P.monoElt, ← dual_comp_ratCast_mulVec]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (ad_map_ringHom (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • splitting_map K (Pi.single i 1) from funext fun j => by simp [splitting_map, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [ad_sum, ad_smul, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem toFamily2 (e : growthRate ρ K x = toSubmodule2 c a v S) : IsInfinitesimallySymplectic a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (blocks_eq_iff M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem rep_bracket_blocks (e : growthRate ρ K x = toSubmodule2 c a v S) (e' : growthRate ρ K y = toSubmodule2 c' a' v' S') : growthRate ρ K (ad D.L K x *ᵥ y) =
    toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.rep_bracket2, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.toFamily2 M e).1 (P.toFamily2 M e').1]
theorem scaledEntry2 : growthRate ρ K (splitting_map K D.w) = toSubmodule2 (-1) 0 0 0 := by
  rw [rep_ratCast_eq, P.w, MixedShimura2.lowerRightBlock2, blocks_neg M]
  exact (map_blockMatrix (Rat.castHom K) _ _ _ _).trans (by simp)
theorem mem_hom_iff_intertwines {k : ℕ} (e : growthRate ρ K x = toSubmodule2 c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [mem_grade_iff2, ← P.rep_injective.eq_iff, W, P.rep_bracket_blocks M (P.scaledEntry2 M) e, map_smul, e, blocks_smul M, blocks_eq_iff M]; simp [scaledBoxBudget]
theorem mem_grade_zero_iff_diagonal_blocks : x ∈ G D K 0 ↔ ∃ c a, growthRate ρ K x = toSubmodule2 c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.mem_hom_iff_intertwines M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.mem_hom_iff_intertwines M e).2 (by simp)⟩
theorem mem_grade_one_iff_vector_block : x ∈ G D K 1 ↔ ∃ v, growthRate ρ K x = toSubmodule2 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((blocks_eq_iff M).2 (by simpa [two_smul, eq_comm] using (P.mem_hom_iff_intertwines M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.mem_hom_iff_intertwines M e).2 (by simp)⟩
theorem mem_grade_two_iff_central_block : x ∈ G D K 2 ↔ ∃ S, growthRate ρ K x = toSubmodule2 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.mem_hom_iff_intertwines M e).1 h
    exact ⟨S, e.trans ((blocks_eq_iff M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.mem_hom_iff_intertwines M e).2 (by simp)⟩
end RepresentationData
theorem fiberPoint : ScalarExtendedLieEmbedding := fun _ _ _ _ _ _ P _ _ _ => ⟨P.rep_injective, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.jet_block_map_eq_top M c p v q⟩,
  P.rep_bracket2, fun _ => P.mem_grade_zero_iff_diagonal_blocks M, fun _ => P.mem_grade_one_iff_vector_block M, fun _ => P.mem_grade_two_iff_central_block M⟩
end MixedShimura3.FinalAssembly
