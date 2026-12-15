/- Reading edition
Constructs generalized inverses and matrix splittings over a field to transfer exactness,
injectivity and surjectivity to maps in a submodule system.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions

@[expose] public section

open Matrix
noncomputable section
namespace AuxiliaryTheory
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_matrix_inner_inverse (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem exists_splitting_of_ker_le_range [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := exists_matrix_inner_inverse t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace SubmoduleModel.Sub
variable {M : SubmoduleModel.{u} K}

theorem comap_bot_eq_map_top_of_exact {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : comap2 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_splitting_of_ker_le_range h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : act2 M.W t x = 0 := hx
    have := arithmeticAction_one_apply (R := K) x
    rw [← hab, arithmeticAction_add_apply, arithmeticAction_mul_apply, arithmeticAction_mul_apply, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change act2 M.W t (act2 M.W s y) = 0
    rw [arithmeticAction_comp_apply, h₀, arithmeticAction_zero_apply]

theorem comap_bot_of_trivial_kernel {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : comap2 t (⊥ : M.Sub μ) = ⊥ := by
  rw [comap_bot_eq_map_top_of_exact (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    map_zero2]

theorem map_top_of_surjective2 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← comap_bot_eq_map_top_of_exact (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, comap_zero2]

end SubmoduleModel.Sub
end AuxiliaryTheory
