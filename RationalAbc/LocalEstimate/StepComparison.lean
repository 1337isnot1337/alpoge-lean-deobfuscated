import RationalAbc.LocalEstimate.ValuedSubspaces
import RationalAbc.LocalEstimate.FiltrationSymmetry

/-!
# Transporting lengths and comparing limiting step values

First, a permutation of coordinates preserves subspace length. The
matrix of coordinate selection has zero kernel, and mapping back
recovers the original subspace. Rank-nullity also gives the image
formula for any matrix with zero kernel. Finite intersections can
be tested on vectors one subspace at a time.

For filtrations x and y at levels a and a − r, the excess value of
the first step is at most dist(x,y)² / r² for r > 0. To pass a
stepwise value comparison through two limits, fix b < a and use
r = (a − b)/2. Comparing twice costs two errors tending to zero.
Then let b approach a from below. This works across different
lattices since only the real values of the steps are compared.

The last four lemmas check order preservation under scaling and
truncation, the scaling rule for translates, and joint continuity
of translation in the filtration and the translation parameter.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M18360
section
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_comap_selection_equiv (e : κ ≃ ι) (X : M.Sub κ) : subspaceLength (M := M) (X.comap2 (selectionMatrix R e)) = subspaceLength X := by
  rw [length_eq_map_add_kernel (selectionMatrix R e)]
  have h₁ : (X.comap2 (selectionMatrix R e)).map (selectionMatrix R e) = X := ext2 fun y => by
    simp only [mem_map_reindex, mem_comap_reindex]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap2 (selectionMatrix R e) ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot2.2 <| by
    have : x ∘ e = 0 := mem_bot2.1 (mem_comap_reindex.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, dim_bot, add_zero]

omit [Fintype κ] in
theorem mem_finite_iInf [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem length_map_of_comap_bot {t : Matrix κ ι R} (h : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) t ⊥ = ⊥) (A : M.Sub ι) :
    subspaceLength (M := M) (A.map t) = subspaceLength A := by
  rw [length_eq_map_add_kernel t A, h, inf_bot_eq, dim_bot, add_zero]

end ValuedSpace
end LinearSystems
end

-- Project 11 · P.M26886
section
open MeasureTheory Filter Topology
open scoped NNReal
namespace LinearSystems
namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem val_step_le_shift_add (x y : LatticeFiltration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (sq_shift_mul_rel_le_dist_sq x y a hr)
  have := val_mono (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem val_step_le_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → LatticeFiltration L}
    {y : α → LatticeFiltration L'} {x₀ : LatticeFiltration L} {y₀ : LatticeFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_val_step_left y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := val_step_le_shift_add x₀ (x n) a hr
  have h₂ := val_step_le_shift_add (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem distribution_eq_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → LatticeFiltration L}
    {y : α → LatticeFiltration L'} {x₀ : LatticeFiltration L} {y₀ : LatticeFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.distribution = y₀.distribution :=
  distribution_eq_of_tail _ fun a => by
    rw [distribution_Ici]
    exact le_antisymm (val_step_le_of_tendsto hy hx (fun n b => (h n b).ge) a)
      (val_step_le_of_tendsto hx hy (fun n b => (h n b).le) a)

theorem smul_mono (t : ℝ≥0) {x y : LatticeFiltration L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [smul_eq_scale, smul_eq_scale, step_scale, step_scale]
  split_ifs
  exacts [le_rfl, h _]

theorem truncate_mono (A : ℝ≥0) {x y : LatticeFiltration L} (h : x ≤ y) : x.truncate A ≤ y.truncate A := fun a => by
  rw [step_truncate, step_truncate]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem smul_translate {t : ℝ≥0} (ht : t ≠ 0) (x : LatticeFiltration L) (c : ℝ) :
    t • x.translate c = (t • x).translate (t * c) := by
  refine LatticeFiltration.ext (funext fun a => ?_)
  rw [step_smul_of_ne_zero ht, step_translate, step_translate, step_smul_of_ne_zero ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_translate {α : Type*} {l : Filter α} {x : α → LatticeFiltration L} {c : α → ℝ} {x₀ : LatticeFiltration L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).translate (c n)) l (𝓝 (x₀.translate c₀)) := by
  have bound : ∀ n, dist ((x n).translate (c n)) (x₀.translate c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(totalValue L) :=
    fun n => (dist_triangle _ (x₀.translate (c n)) _).trans (add_le_add (dist_translate _ _ _).le
      (dist_le_of_le_shift (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(totalValue L))

end LatticeFiltration
end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
