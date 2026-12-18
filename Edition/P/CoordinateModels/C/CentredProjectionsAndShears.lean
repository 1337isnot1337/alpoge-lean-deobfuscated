/- Reading edition
A centred projection fixes the zeroth and all sufficiently late basis vectors and
preserves coordinate zero. For an idempotent with these properties, graded limits of
the affine-line filtrations, operators and torus units for v agree with those for π v.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointsOfLevelLists
public import P.CoordinateModels.D.DyadicAssociatedGradedLimits
import P.CoordinateModels.S.SubmodulesModPowerPrime

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

theorem act_shear_hyp [Fact p.Prime] (a : ℕ) (u : LevelVector p m) : modularAction (transvectionElem a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : LinearGroup p m) a, (transvectionElem a u).1 v = v := fun v hWitness => by
    rw [transvectionElem_apply, mem_hyp_one_iff.1 hWitness, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hWitness => ⟨v, hWitness, fix v hWitness⟩
  rintro _ ⟨v, hWitness, rfl⟩
  exact (fix v hWitness).symm ▸ hWitness

theorem shear_basis (a : ℕ) (u : LevelVector p m) : (transvectionElem a u).1 (basisVector a) = basisVector a + u.erase a := by
  rw [transvectionElem_apply, Finsupp.single_eq_same, one_smul]

theorem shear_erase (a : ℕ) (u : LevelVector p m) : transvectionElem a (u.erase a) = transvectionElem a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [transvectionElem_apply, transvectionElem_apply, Finsupp.erase_idem]

structure IsCentredProj (π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) : Prop where
  idem : ∀ v, π (π v) = π v
  eventually_fixes_basis : ∀ᶠ l in atTop, π (basisVector l) = basisVector l
  centre : π (basisVector 0) = basisVector 0
  coord : ∀ v, π v 0 = v 0

namespace IsCentredProj
variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h : IsCentredProj π)
include h

theorem sub_mem_ker (v : LevelVector p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isCompl_ker_range : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ hWitness ⟨w, rfl⟩
    rw [← h.idem w]; exact hWitness
  · exact Submodule.mem_sup.2 ⟨_, h.sub_mem_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem range_cofinite : isCofinite (LinearMap.range π) := h.eventually_fixes_basis.mono fun _ hl => ⟨_, hl⟩

theorem ker_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.eventually_fixes_basis
  refine Submodule.fg_def.2 ⟨(fun l => basisVector l - π (basisVector l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hWitness => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_mem_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => basisVector l - π (basisVector l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hWitness hw => rw [map_add, add_sub_add_comm]; exact add_mem hWitness hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 hWitness] using key v

theorem ker_coord_zero {v : LevelVector p m} (hWitness : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 hWitness, Finsupp.zero_apply]

theorem proj_centre_add (v : LevelVector p m) : π (basisVector 0 + v.erase 0) = basisVector 0 + (π v).erase 0 := by
  have e : ∀ w : LevelVector p m, w.erase 0 = w - w 0 • basisVector 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem span_sup_ker (x : LevelVector p m) : spanSingleton x ⊔ LinearMap.ker π = spanSingleton (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_mem_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_mem_ker x), by abel⟩

theorem disjoint_span_ker_of_apply_eq_one {x : LevelVector p m} (hx : x 0 = 1) : Disjoint (spanSingleton x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v hWitness hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hWitness
  have hc : c = 0 := by simpa [hx] using h.ker_coord_zero hv'
  rw [hc, zero_smul]
end IsCentredProj

theorem exists_proj_list {β : Type} (𝔴 : List (LevelVector p m × β)) :
    ∃ π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m, IsCentredProj π ∧ ∃ z : List ((LevelVector p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVector q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra hNonzero
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 hNonzero⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → LevelVector p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else basisVector n
  let π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m := Finsupp.linearCombination _ f
  have hProj : ∀ n, π (basisVector n) = f n := fun n => by simp [π]
  have low : ∀ v : LevelVector p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v hWitness => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (hWitness n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (basisVector n)) = π (basisVector n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [hProj]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (basisVector n) = basisVector n := by rw [hProj]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [hProj]; exact dite_eq_right (by omega)
  · rw [hProj]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (basisVector n) 0 = basisVector n 0
    rw [hProj]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [hProj, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem exists_perm_lift {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨zNext, hz', e''⟩ := ih' z' e'
    exact ⟨zNext, hz.trans hz', e''⟩

namespace GradingRep
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : GradingRep M} {u u₀ v v₀ : (EndomorphismAlgebra M)ˣ}
def IsUnitLimit (n : GradingRep M) (u u₀ : (EndomorphismAlgebra M)ˣ) : Prop := n.HasGradedOperatorLimit u.1 u₀.1 ∧ n.HasGradedOperatorLimit u⁻¹.1 u₀⁻¹.1
theorem IsUnitLimit.one2 : n.IsUnitLimit 1 1 := ⟨HasGradedOperatorLimit.one2, HasGradedOperatorLimit.one2⟩
theorem IsUnitLimit.inv2 (h : n.IsUnitLimit u u₀) : n.IsUnitLimit u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem IsUnitLimit.mul (h : n.IsUnitLimit u u₀) (h' : n.IsUnitLimit v v₀) : n.IsUnitLimit (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end GradingRep

namespace EquivariantGaussianEmbedding
variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ)

theorem actGrading_shear (v : LevelVector p m) : X.actGrading (transvectionElem 0 v) (X.coordGrading 0) = X.affineLineGrading v := by
  rw [← X.base_grading_zero, X.actGrading_affineLineGrading (act_shear_hyp 0 v) (shear_basis 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem act_shear_span (v : LevelVector p m) : X.a (transvectionElem 0 v) • X.ζ (spanSingleton (basisVector 0)) = (X.affineLineGrading v).up := by
  rw [X.action_smul_zeta _ (.inl (Submodule.fg_span_singleton _)), act_span, Set.image_singleton, shear_basis]; rfl

theorem torConj_erase (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) : X.torusConjugate a (u.erase a) D t = X.torusConjugate a u D t := by
  rw [torusConjugate, torusConjugate, shear_erase]

theorem levelOrbitPoint_erase (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) : X.levelOrbitPoint D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.levelOrbitPoint D 𝔴 := by
  simp only [levelOrbitPoint, levelProduct, List.map_map, Function.comp_def, torConj_erase]

variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h : IsCentredProj π)
def projGrading : GradingRep Ω := X.gradingOfIsCompl h.ker_fg h.range_cofinite h.isCompl_ker_range

theorem up_proj (v : LevelVector p m) : (X.projGrading h).HasGradedFiltrationLimit (X.affineLineGrading v).up (X.affineLineGrading (π v)).up := by
  have one : ∀ w : LevelVector p m, (basisVector 0 + w.erase 0 : LevelVector p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : LevelVector p m, isTame (spanSingleton x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.projGrading h).HasGradedFiltrationLimit (X.ζ (spanSingleton _)) (X.ζ (spanSingleton _))
  refine .of_same_law_and_box (X.complGrading_cancels _ _ _ (fg _) ?_) ((X.law_eq_basis_zero (one _)).trans (X.law_eq_basis_zero (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.proj_centre_add v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.zeta_sup_disjoint (fg _) (.inl h.ker_fg) (h.disjoint_span_ker_of_apply_eq_one (one _)),
      ← X.zeta_sup_disjoint (fg _) (.inl h.ker_fg) (h.disjoint_span_ker_of_apply_eq_one (one _)), h.span_sup_ker, h.proj_centre_add]

theorem down_proj (v : LevelVector p m) : (X.projGrading h).HasGradedFiltrationLimit (X.affineLineGrading v).down2 (X.affineLineGrading (π v)).down2 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => mem_hyp_one_iff.2 (h.ker_coord_zero hw)
  refine .of_cancels (x := X.ζ (hyp 1 0)) (X.complGrading_cancels _ _ _ (.inr (cofinite_hyp 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isCompl_ker_range.sup_eq_top, top_inf_eq]

theorem app_proj (v : LevelVector p m) (f : ℝ → PrimeFieldClosure p) : (X.projGrading h).HasGradedOperatorLimit ((X.affineLineGrading v).evalCalc f) ((X.affineLineGrading (π v)).evalCalc f) := by
  have hCancels : (X.affineLineGrading v).CancelsOnSteps (X.ζ (LinearMap.ker π)) :=
    X.baseGrading_cancels v (.inl h.ker_fg) fun _ hw => mem_hyp_one_iff.2 (h.ker_coord_zero hw)
  exact GradingRep.HasGradedOperatorLimit.of_funCalc (m := X.projGrading h) hCancels (X.up_proj h v) (X.down_proj h v) f

theorem tor_proj (v : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    (X.projGrading h).IsUnitLimit ((X.affineLineGrading v).tor p D t) ((X.affineLineGrading (π v)).tor p D t) :=
  ⟨X.app_proj h v _, by rw [← map_inv, ← map_inv]; exact X.app_proj h v _⟩
end EquivariantGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
