/- Reading edition
Defines Gaussian rank functions via log-convex interpolation and a Gaussian pair formula,
proves reflection stability, and derives lattice interpolation inequalities and lattice
interpolation models for their realizations.
-/

module

public import P.Auxiliary.T.TaggedMatrixRankRealizations
import P.Auxiliary.R.RankRealizationRelativeMeasure

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure IsGaussianRank (r : TaggedMatrixRank E E) : Prop where
  symmetry2 : r.IsEigen
  extendColumns : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ compositeMap : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨compositeMap, β'⟩ a) m : ℝ) ^ θ
  extendRows : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.one2 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem le_of_le_geom_mean_of_eq {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace IsGaussianRank
variable {r : TaggedMatrixRank E E} (h : IsGaussianRank r) (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem reflect2 : IsGaussianRank r.reflect2 := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.neg2 ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.neg2 (Tag.neg2 ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.symmetry2.reflect2, fun b a M ξ compositeMap β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [OrderedMatrixRank.dual_rank_apply, e, Tag.neg2, mul_neg, neg_add] using
      h.extendRows (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) M.transpose ξ compositeMap (-β) (-β') θ hθ
  · simpa only [OrderedMatrixRank.dual_rank_apply, e, Tag.neg2, mul_neg, neg_add] using
      h.extendColumns (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [OrderedMatrixRank.one2, OrderedMatrixRank.dual_rank_apply, Function.comp_def, Tag.neg2, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem one_eq_exp (ξ ζ : E) (c d : ℝ) :
    r.one2 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [OrderedMatrixRank.one2] at hp
  rw [OrderedMatrixRank.one2, z ξ c, h.symmetry2.col, z ζ d, h.symmetry2.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem U_interpolate_le_sup (ξ compositeMap : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨compositeMap, c'⟩ ⊔ ρ.low b := by
  have hx := le_of_le_geom_mean_of_eq (h.extendColumns b ![(⟨ξ, c⟩ : Tag E), ⟨compositeMap, c'⟩] (fun _ _ => 1) ξ compositeMap c c' θ hθ)
    (SubmoduleEstimates.rank_nonneg3 r b _) (SubmoduleEstimates.rank_repeat_column ρ b ![⟨ξ, c⟩, ⟨compositeMap, c'⟩] 0)
    (SubmoduleEstimates.rank_repeat_column ρ b ![⟨ξ, c⟩, ⟨compositeMap, c'⟩] 1)
  rw [← SubmoduleEstimates.high_pair]
  refine (SubmoduleEstimates.unitRelativeMeasure ρ.M).le_sup_of_rel_sup_le ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← SubmoduleEstimates.high_option, ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.rel_high_low_eq_ofReal]
    exact ENNReal.ofReal_ne_top

theorem inf_le_K_interpolate (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := le_of_le_geom_mean_of_eq (h.extendRows ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (SubmoduleEstimates.rank_nonneg3 r _ a) (SubmoduleEstimates.rank_repeat_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (SubmoduleEstimates.rank_repeat_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← SubmoduleEstimates.low_pair]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (SubmoduleEstimates.unitRelativeMeasure ρ.M).dualValuation.le_sup_of_rel_sup_le ?_ ?_ <;>
    dsimp only [SubmoduleEstimates.RelativeMeasure.dualValuation, SubmoduleEstimates.unitRelativeMeasure, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← SubmoduleEstimates.low_option, ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.rel_high_low_eq_ofReal]
    exact ENNReal.ofReal_ne_top

private def gaussianLattice : SubmoduleEstimates.TaggedLatticeModel E (ρ.Sub Unit) where
  __ := SubmoduleEstimates.unitRelativeMeasure ρ.M
  U := ρ.U
  K := ρ.K
  monoLeft := ρ.monoLeft
  monoRight := ρ.monoRight
  pair ξ ζ c d := (ρ.rel_U_K_eq_one _ _).trans (by rw [h.one_eq_exp])
  U_interpolate_le_sup ξ compositeMap c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.U_interpolate_le_sup ρ ξ compositeMap c c' hθ b
  inf_le_K_interpolate ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.inf_le_K_interpolate ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := SubmoduleEstimates.rel_high_shift h.symmetry2 ρ c (fun _ : Unit => u) b
    simp only [RankRealization.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    SubmoduleEstimates.rel_inf_sup_eq_of_row_le (SubmoduleEstimates.pull_shift_both_N h.symmetry2 c) ρ
      (ρ.pull (SubmoduleEstimates.tagShiftOrderHom E c) (SubmoduleEstimates.tagShiftOrderHom E c)) u₀ u₁ u k b i hi

private def dualGaussianLattice : SubmoduleEstimates.TaggedLatticeModel E (ρ.Sub Unit)ᵒᵈ where
  __ := (SubmoduleEstimates.unitRelativeMeasure ρ.M).dualValuation
  U t := OrderDual.toDual (ρ.K t.neg2)
  K t := OrderDual.toDual (ρ.U t.neg2)
  monoLeft _ _ h := ρ.monoRight ⟨h.1.symm, neg_le_neg h.2⟩
  monoRight _ _ h := ρ.monoLeft ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_U_K_eq_one _ _).trans
    (by rw [Tag.neg2, Tag.neg2, h.one_eq_exp, norm_sub_rev]; congr 2; ring)
  U_interpolate_le_sup ξ compositeMap c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.inf_le_K_interpolate ρ ξ compositeMap (-c) (-c') hθ (Tag.neg2 ∘ b)).trans
      (ρ.monoRight ⟨rfl, by simp only [Tag.neg2]; linarith⟩)
  inf_le_K_interpolate ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.U_interpolate_le_sup ρ ζ ζ' (-d) (-d') hθ (Tag.neg2 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := SubmoduleEstimates.rel_low_shift h.symmetry2 ρ (-c) (Tag.neg2 ∘ b) (fun _ : Unit => u.neg2)
    simp only [RankRealization.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← SubmoduleEstimates.neg_up_eq_up_neg] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := SubmoduleEstimates.rel_sup_inf_eq_of_column_le (SubmoduleEstimates.pull_shift_both_N h.symmetry2 (-c)) ρ
      (ρ.pull (SubmoduleEstimates.tagShiftOrderHom E (-c)) (SubmoduleEstimates.tagShiftOrderHom E (-c)))
      u₀.neg2 u₁.neg2 u.neg2 k.neg2 (Tag.neg2 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, SubmoduleEstimates.neg_up_eq_up_neg]
    exact this

theorem tendsto_rel_interpolation (ξ compositeMap : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨compositeMap, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨compositeMap, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (gaussianLattice h ρ).interpolation_rel_tendsto_zero ξ compositeMap c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem U_le_sup_opposite_shifts (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (gaussianLattice h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem inf_opposite_shifts_le_K (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.neg2.neg2 = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (dualGaussianLattice h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.neg2 ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [dualGaussianLattice, Tag.neg2, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end IsGaussianRank
end AuxiliaryTheory.PlanarValuation
