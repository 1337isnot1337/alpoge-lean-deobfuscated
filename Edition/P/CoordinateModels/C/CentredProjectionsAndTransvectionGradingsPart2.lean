/- Reading edition
Introduces idempotent centred projections fixing the first basis vector and eventually all
basis vectors, proves kernel and range complementarity, and builds a projection grading to
which affine line gradings converge.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointProductsPart2
public import P.CoordinateModels.D.DyadicGradedLimitsOfOperators
import P.CoordinateModels.L.LowBlocksTamenessAndLogIndicesPart2
import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSetsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

theorem act_shear_hyp [Fact p.Prime] (a : ℕ) (u : LevelVector p m) : modularAction (transvectionElem a u) (hyp 1 a) = hyp 1 a :=
  modularAction_eq_of_mem_iff fun v => by simp [mem_hyp_one_iff, transvectionElem_apply]

theorem shear_erase (a : ℕ) (u : LevelVector p m) : transvectionElem a (u.erase a) = transvectionElem a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [transvectionElem_apply])

structure IsCentredProj (π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) : Prop where
  idem : ∀ v, π (π v) = π v
  eventually_low_gap_top : ∀ᶠ l in atTop, π (basisVector l) = basisVector l
  centre : π (basisVector 0) = basisVector 0
  coord : ∀ v, π v 0 = v 0

namespace IsCentredProj
variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h : IsCentredProj π)
include h

theorem sub_mem_ker (v : LevelVector p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isCompl_step_of_no_atom : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem range_cofinite : isCofinite (LinearMap.range π) := h.eventually_low_gap_top.mono fun _ hl => ⟨_, hl⟩

theorem ker_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.eventually_low_gap_top
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (basisVector l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show basisVector l - π (basisVector l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem ker_coord_zero {v : LevelVector p m} (hWitness : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 hWitness, Finsupp.zero_apply]

private theorem ker_le_hyp_zero : LinearMap.ker π ≤ hyp 1 0 := fun _ hWitness => mem_hyp_one_iff.2 (h.ker_coord_zero hWitness)

theorem proj_centre_add (v : LevelVector p m) : π (basisVector 0 + v.erase 0) = basisVector 0 + (π v).erase 0 := by
  have e (w : LevelVector p m) : w.erase 0 = w - w 0 • basisVector 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem span_sup_ker (x : LevelVector p m) : toFamily2 x ⊔ LinearMap.ker π = toFamily2 (π x) ⊔ LinearMap.ker π := by
  have k := h.sub_mem_ker x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem disjoint_span_ker_of_apply_eq_one {x : LevelVector p m} (hx : x 0 = 1) : Disjoint (toFamily2 x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.ker_coord_zero hk
  simp_all
end IsCentredProj

theorem exists_proj_list {β : Type} (𝔴 : List (LevelVector p m × β)) :
    ∃ π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m, IsCentredProj π ∧ ∃ z : List ((LevelVector p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVector q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → LevelVector p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else basisVector k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have hPiOnBasis (k : ℕ) : π (basisVector k) = f k := by simp [π]
  have fix (v : LevelVector p m) (hWitness : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (hWitness j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (basisVector k)) = π (basisVector k) := by
    rw [hPiOnBasis]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = basisVector k from dite_eq_right c, hPiOnBasis, show f k = basisVector k from dite_eq_right c]
  have coord (k : ℕ) : π (basisVector k) 0 = basisVector k 0 := by
    rw [hPiOnBasis]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = basisVector k from dite_eq_right c]
  have hPiIdempotent : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun hPiIdempotent,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (hPiOnBasis l).trans (dite_eq_right (by omega))⟩,
    (hPiOnBasis 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (hPiOnBasis _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem exists_perm_lift {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace GradingRep
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : GradingRep M} {u u₀ v v₀ : (Compatibility M)ˣ}
def IsUnitLimit (n : GradingRep M) (u u₀ : (Compatibility M)ˣ) : Prop := n.HasGradedOperatorLimit u.1 u₀.1 ∧ n.HasGradedOperatorLimit u⁻¹.1 u₀⁻¹.1
theorem IsUnitLimit.one2 : n.IsUnitLimit 1 1 := ⟨.one2, .one2⟩
theorem IsUnitLimit.inv2 (h : n.IsUnitLimit u u₀) : n.IsUnitLimit u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem IsUnitLimit.mul (h : n.IsUnitLimit u u₀) (h' : n.IsUnitLimit v v₀) : n.IsUnitLimit (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end GradingRep

namespace TorusOrbits
variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem limitSmul_shear (v : LevelVector p m) : X.actGrading (transvectionElem 0 v) (X.coordGrading 0) = X.affineLineGrading v := by
  rw [← base_grading_zero, X.limitSmul_baseGrading (act_shear_hyp 0 v) (shear_basis_self 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem act_shear_span (v : LevelVector p m) : X.a (transvectionElem 0 v) • X.ζ (toFamily2 (basisVector 0)) = (X.affineLineGrading v).up := by
  rw [X.action_smul_zeta _ (.inl (Submodule.fg_span_singleton _)), modularAction_span_singleton, shear_basis_self]
  rfl

theorem tensorPow_erase (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.scale2 D 𝔴 := by
  simp [scale2, levelProduct, indicatorWeight, shear_erase, Function.comp_def]

variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h : IsCentredProj π)
def projGrading : GradingRep Ω := X.exists_iterated_contraction h.ker_fg h.range_cofinite h.isCompl_step_of_no_atom

theorem up_proj (v : LevelVector p m) : (X.projGrading h).HasGradedFiltrationLimit (X.affineLineGrading v).up (X.affineLineGrading (π v)).up := by
  have one (w : LevelVector p m) : (basisVector 0 + w.erase 0 : LevelVector p m) 0 = 1 := by simp
  have ad (w : LevelVector p m) : isTame (toFamily2 w) := .inl (Submodule.fg_span_singleton w)
  have e := h.proj_centre_add v
  refine .of_same_law_and_box (X.complGrading_cancels _ _ _ (ad _) ?_)
    ((X.law_eq_basis_zero (one v)).trans (X.law_eq_basis_zero (one _)).symm) ?_
  · have hN : toFamily2 (basisVector 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (toFamily2 _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (toFamily2 _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.zeta_sup_disjoint (ad _) (.inl h.ker_fg) (h.disjoint_span_ker_of_apply_eq_one (one v)),
      ← X.zeta_sup_disjoint (ad _) (.inl h.ker_fg) (h.disjoint_span_ker_of_apply_eq_one (one _)), h.span_sup_ker, e]

theorem down_proj (v : LevelVector p m) : (X.projGrading h).HasGradedFiltrationLimit (X.affineLineGrading v).down2 (X.affineLineGrading (π v)).down2 := by
  refine .of_cancels (X.complGrading_cancels _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.ker_le_hyp_zero, inf_comm, ← sup_inf_assoc_of_le _ h.ker_le_hyp_zero,
    h.isCompl_step_of_no_atom.sup_eq_top, top_inf_eq]

theorem app_proj (v : LevelVector p m) (f : ℝ → PrimeFieldClosure p) : (X.projGrading h).HasGradedOperatorLimit ((X.affineLineGrading v).subst_computed_inputs f) ((X.affineLineGrading (π v)).subst_computed_inputs f) :=
by
  have k : (X.affineLineGrading v).CancelsOnSteps (X.projGrading h).up := X.baseGrading_cancels v (.inl h.ker_fg) h.ker_le_hyp_zero
  exact GradingRep.HasGradedOperatorLimit.subst_computed_inputs k (X.up_proj h v) (X.down_proj h v) f

theorem tor_proj (v : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    (X.projGrading h).IsUnitLimit ((X.affineLineGrading v).tor p D t) ((X.affineLineGrading (π v)).tor p D t) := by
  rw [GradingRep.IsUnitLimit, ← map_inv, ← map_inv, GradingRep.tor_val, GradingRep.tor_val, GradingRep.tor_val, GradingRep.tor_val]
  exact ⟨X.app_proj h v _, X.app_proj h v _⟩
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
