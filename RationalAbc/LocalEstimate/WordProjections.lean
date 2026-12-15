import RationalAbc.LocalEstimate.FrameSystem

/-!
# Distinct coordinates for a finite word

Archive P.M22993. Choose d > 0 beyond all coordinates in the word.
Assign successive letters fresh coordinates d, d+1, … . Send the basis
vector at each new coordinate to its old vector with coordinate 0
erased. The map fixes all other basis vectors. Its image on the new
indices lies strictly below d, so the map is idempotent.

The kernel and image give a complementary pair. Dyadic grading along
this pair (P.M89363:16–26) carries each perturbed line to the line for its projection.
It also transports the torus and its inverse. This is the step needed
to transfer a permutation estimate from words of distinct basis vectors
to arbitrary words. The estimate itself comes later, in P.M99968:136–142.

The FrameSystem record keeps the action, equivariance and block laws of
P.M30832. It omits the unused normality, flatness, base, residue and extension
conditions. See FrameSystem for P.M92575:66–74,162,242–252, which
supply the distribution comparison and the transport of the line pair.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems RationalAbcReading.LocalGeometry.LinearSystems.Coordinates
open RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
open RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.FrameSystem
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates
open MetricCone

variable {p m : ℕ}

theorem image_hyperplane_shear [Fact p.Prime] (a : ℕ) (u : BlockVector p m) : BlockFrame.image (BlockFrame.shear a u) (frameHyperplane 1 a) = frameHyperplane 1 a := by
  have fix : ∀ v ∈ frameHyperplane (1 : BlockFrame p m) a, (BlockFrame.shear a u).1 v = v := fun v hv => by
    rw [BlockFrame.shear_apply, BlockSupport.mem_hyperplane.1 hv, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hv => ⟨v, hv, fix v hv⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (fix v hv).symm ▸ hv

theorem shear_basisVector (a : ℕ) (u : BlockVector p m) : (BlockFrame.shear a u).1 (basisVector a) = basisVector a + u.erase a := by
  rw [BlockFrame.shear_apply, Finsupp.single_eq_same, one_smul]

theorem shear_erase (a : ℕ) (u : BlockVector p m) : BlockFrame.shear a (u.erase a) = BlockFrame.shear a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [BlockFrame.shear_apply, BlockFrame.shear_apply, Finsupp.erase_idem]

structure WordProjection (π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m) : Prop where
  idem : ∀ v, π (π v) = π v
  fixesTail : ∀ᶠ l in atTop, π (basisVector l) = basisVector l
  centre : π (basisVector 0) = basisVector 0
  coord : ∀ v, π v 0 = v 0

namespace WordProjection
variable {π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} (h : WordProjection π)
include h

theorem sub_apply_mem_ker (v : BlockVector p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isCompl_ker_range : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ hv ⟨w, rfl⟩
    rw [← h.idem w]; exact hv
  · exact Submodule.mem_sup.2 ⟨_, h.sub_apply_mem_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem range_containsTail : ContainsTail (LinearMap.range π) := h.fixesTail.mono fun _ hl => ⟨_, hl⟩

theorem fg_ker : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.fixesTail
  refine Submodule.fg_def.2 ⟨(fun l => basisVector l - π (basisVector l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_apply_mem_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => basisVector l - π (basisVector l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, add_sub_add_comm]; exact add_mem hv hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 hv] using key v

theorem zero_of_mem_ker {v : BlockVector p m} (hv : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 hv, Finsupp.zero_apply]

theorem map_perturbed (v : BlockVector p m) : π (basisVector 0 + v.erase 0) = basisVector 0 + (π v).erase 0 := by
  have e : ∀ w : BlockVector p m, w.erase 0 = w - w 0 • basisVector 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem span_sup_ker (x : BlockVector p m) : vectorSpan x ⊔ LinearMap.ker π = vectorSpan (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_apply_mem_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_apply_mem_ker x), by abel⟩

theorem disjoint_ker {x : BlockVector p m} (hx : x 0 = 1) : Disjoint (vectorSpan x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v hv hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hc : c = 0 := by simpa [hx, basisVector] using h.zero_of_mem_ker hv'
  rw [hc, zero_smul]
end WordProjection

theorem exists_word_projection {β : Type} (𝔴 : List (BlockVector p m × β)) :
    ∃ π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m, WordProjection π ∧ ∃ z : List ((BlockVector p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVector q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra nonzero
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 nonzero⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → BlockVector p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else basisVector n
  let π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m := Finsupp.linearCombination _ f
  have basis_apply : ∀ n, π (basisVector n) = f n := fun n => by simp [π, basisVector]
  have low : ∀ v : BlockVector p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v hv => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (hv n e)
    simp [f, this, basisVector]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (basisVector n)) = π (basisVector n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [basis_apply]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (basisVector n) = basisVector n := by rw [basis_apply]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [basis_apply]; exact dite_eq_right (by omega)
  · rw [basis_apply]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (basisVector n) 0 = basisVector n 0
    rw [basis_apply]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [basis_apply, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem lift_mapped_permutation {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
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
    obtain ⟨zFinal, hz', e''⟩ := ih' z' e'
    exact ⟨zFinal, hz.trans hz', e''⟩

namespace OppositePair
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {n : OppositePair M} {u u₀ v v₀ : (SpectralOperator M)ˣ}
def UnitDiagonalLimit (n : OppositePair M) (u u₀ : (SpectralOperator M)ˣ) : Prop := n.DiagonalLimit u.1 u₀.1 ∧ n.DiagonalLimit u⁻¹.1 u₀⁻¹.1
theorem UnitDiagonalLimit.one : UnitDiagonalLimit n 1 1 := ⟨.one, .one⟩
theorem UnitDiagonalLimit.inv (h : UnitDiagonalLimit n u u₀) : UnitDiagonalLimit n u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem UnitDiagonalLimit.mul (h : UnitDiagonalLimit n u u₀) (h' : UnitDiagonalLimit n v v₀) : UnitDiagonalLimit n (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end OppositePair

namespace GaussianGrid.FrameSystem
variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianGrid.FrameSystem m Ω κ)

theorem transport_shear (v : BlockVector p m) : X.transport (BlockFrame.shear 0 v) (X.coordinatePair 0) = X.linePair v := by
  rw [← X.linePair_zero, X.transport_linePair (image_hyperplane_shear 0 v) (shear_basisVector 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem shear_line (v : BlockVector p m) : X.actionHom (BlockFrame.shear 0 v) • X.assign (vectorSpan (basisVector 0)) = (X.linePair v).up := by
  rw [X.equivariant _ (.inl (Submodule.fg_span_singleton _)), image_span, Set.image_singleton, shear_basisVector] <;> rfl

theorem letterAt_erase (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) : X.letterAt a (u.erase a) D t = X.letterAt a u D t := by
  rw [letterAt, letterAt, shear_erase]

theorem wordOrbit_erase (D : ℕ) (𝔴 : List (BlockVector p m × PrimeFieldClosure p)) : X.wordOrbit D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.wordOrbit D 𝔴 := by
  simp only [wordOrbit, wordAction, List.map_map, Function.comp_def, letterAt_erase]

variable {π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} (h : WordProjection π)
def projectionPair : OppositePair Ω := X.complementaryPair h.fg_ker h.range_containsTail h.isCompl_ker_range

theorem gradedLimit_up (v : BlockVector p m) : (projectionPair X h).GradedLimit (X.linePair v).up (X.linePair (π v)).up := by
  have one : ∀ w : BlockVector p m, (basisVector 0 + w.erase 0 : BlockVector p m) 0 = 1 := fun w => by simp [basisVector]
  have fg : ∀ x : BlockVector p m, Admissible (vectorSpan x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (projectionPair X h).GradedLimit (X.assign (vectorSpan _)) (X.assign (vectorSpan _))
  refine .of_distribution_box_eq (X.cancels_of_split h.fg_ker h.range_containsTail h.isCompl_ker_range (fg _) ?_) ((X.line_distribution (one _)).trans (X.line_distribution (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.map_perturbed v⟩
  · change _ ⊞₂ X.assign (LinearMap.ker π) = _ ⊞₂ X.assign (LinearMap.ker π)
    rw [← X.assign_sup (fg _) (.inl h.fg_ker) (h.disjoint_ker (one _)),
      ← X.assign_sup (fg _) (.inl h.fg_ker) (h.disjoint_ker (one _)), h.span_sup_ker, h.map_perturbed]

theorem gradedLimit_down (v : BlockVector p m) : (projectionPair X h).GradedLimit (X.linePair v).down (X.linePair (π v)).down := by
  have le : LinearMap.ker π ≤ frameHyperplane 1 0 := fun w hw => BlockSupport.mem_hyperplane.2 (h.zero_of_mem_ker hw)
  refine .of_cancels (x := X.assign (frameHyperplane 1 0)) (X.cancels_of_split h.fg_ker h.range_containsTail h.isCompl_ker_range (.inr (frameHyperplane_containsTail 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isCompl_ker_range.sup_eq_top, top_inf_eq]

theorem diagonalLimit_spectralEval (v : BlockVector p m) (f : ℝ → PrimeFieldClosure p) : (projectionPair X h).DiagonalLimit ((X.linePair v).spectralEval f) ((X.linePair (π v)).spectralEval f) := by
  have cancels : (X.linePair v).CancelsOnSteps (X.assign (LinearMap.ker π)) :=
    X.line_cancels v (.inl h.fg_ker) fun _ hw => BlockSupport.mem_hyperplane.2 (h.zero_of_mem_ker hw)
  exact OppositePair.DiagonalLimit.spectralEval (m := projectionPair X h) cancels (gradedLimit_up X h v) (gradedLimit_down X h v) f

theorem unitDiagonalLimit_torus (v : BlockVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    OppositePair.UnitDiagonalLimit (projectionPair X h) ((X.linePair v).torus p D t) ((X.linePair (π v)).torus p D t) :=
  ⟨diagonalLimit_spectralEval X h v _, by rw [← map_inv, ← map_inv]; exact diagonalLimit_spectralEval X h v _⟩
end GaussianGrid.FrameSystem

end LinearSystems.Coordinates
end RationalAbcReading.LocalGeometry
end
