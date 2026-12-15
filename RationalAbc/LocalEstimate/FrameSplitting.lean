import RationalAbc.LocalEstimate.FrameConditions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite prefixes, tails and relative index

Rational abc, P.M00706. Finite generation means being supported inside a
finite initial block. Containing a tail means containing every standard
basis vector from some index onward. These conditions are disjoint, and
their union is closed under joins, meets and finite changes of basis.

A prefix assigns a level to each of finitely many frame vectors. A level i
between 0 and m+1 contributes exactly i to the base-p logarithm of the size of
the prefix. We prove this by splitting off the last vector and using the
modular identity for logIndex N ⊥ with N finitely generated. We check
nonzero index before taking the logarithm of a product.

The archive extends arbitrary finite independent families in P.M07926:275–278.
PrimitiveFrame proves the singleton case for IsFrameVector, detected by reduction mod p.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
variable {p m : ℕ}

def initialBlock (p m d : ℕ) : BlockSubmodule p m := Finsupp.supported _ _ (Set.Iio d)

/-- The vector can be the first column of a finite change of basis. -/
def IsFrameVector (a : BlockVector p m) : Prop := ∃ g : BlockFrame p m, frameVector g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : BlockSubmodule p m} {g g' : BlockFrame p m} {d : ℕ} {j : Fin d → ℕ}

theorem fg_iff_finite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_initialBlock : N.FG ↔ ∃ d, N ≤ initialBlock p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (initialBlock p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact fg_iff_finite.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem ContainsTail.not_fg (h : ContainsTail N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := fg_iff_le_initialBlock.1 fg
  obtain ⟨l, mem, hge⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (basisVector l : BlockVector p m).support := by simpa using FrameBoxes.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 hge)

theorem ContainsTail.mono (h : ContainsTail N) (le : N ≤ N') : ContainsTail N' := Eventually.mono h fun _ hl => le hl
theorem ContainsTail.inf (h : ContainsTail N) (h' : ContainsTail N') : ContainsTail (N ⊓ N') := h.and h'
theorem top_containsTail : ContainsTail (⊤ : BlockSubmodule p m) := .of_forall fun _ => trivial
theorem frameTail_containsTail (g : BlockFrame p m) (d : ℕ) : ContainsTail (frameTail g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed hge
  exact Submodule.subset_span ⟨l, hge, fixed⟩

theorem frameHyperplane_containsTail (g : BlockFrame p m) (l : ℕ) : ContainsTail (frameHyperplane g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem fg_levelSpan (a : BlockVector p m) (i : ℕ) : (levelSpan a i).FG := Submodule.fg_span_singleton _
theorem fg_framePrefix (g : BlockFrame p m) (j : Fin d → ℕ) : (framePrefix g j).FG := Submodule.fg_iSup _ fun _ => fg_levelSpan _ _
theorem fg_initialBlock (d : ℕ) : (initialBlock p m d).FG := fg_iff_le_initialBlock.2 ⟨d, le_rfl⟩
theorem fg_of_le (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := fg_iff_le_initialBlock.1 h
  exact fg_iff_le_initialBlock.2 ⟨d, le.trans le'⟩

theorem Admissible.sup (h : Admissible N) (h' : Admissible N') : Admissible (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => ContainsTail.mono h' le_sup_right
  · exact .inr (ContainsTail.mono h le_sup_left)

theorem Admissible.inf (h : Admissible N) (h' : Admissible N') : Admissible (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (fg_of_le h inf_le_left)
  · exact h'.imp (fun h' => fg_of_le h' inf_le_right) (ContainsTail.inf h)

theorem DiagonalIn.admissible (h : DiagonalIn g N) : Admissible N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (fg_framePrefix g j)
  · exact .inr (ContainsTail.mono (frameTail_containsTail g d) le_sup_right)

theorem AvoidsOrContains.admissible {l : ℕ} (h : AvoidsOrContains g l N) : Admissible N := h.imp And.left And.left
private theorem initialBlock_eq_prefix (d : ℕ) : initialBlock p m d = framePrefix 1 fun _ : Fin d => m + 1 := by
  rw [FrameBoxes.full_prefix_eq_span, initialBlock, Finsupp.supported_eq_span_single]
  rfl

private theorem prefix_tail_compl (g : BlockFrame p m) (d : ℕ) : IsCompl (framePrefix g fun _ : Fin d => m + 1) (frameTail g d) := by
  simpa only [FrameBoxes.full_prefix_eq_span, frameTail, Set.compl_Iio] using FrameBoxes.isCompl_spans g (Set.Iio d)

private theorem initial_tail_compl (d : ℕ) : IsCompl (initialBlock p m d) (frameTail 1 d) := initialBlock_eq_prefix (p := p) (m := m) d ▸ prefix_tail_compl 1 d

theorem split_off_tail (h : ∀ l, d ≤ l → basisVector l ∈ C) : C = C ⊓ initialBlock p m d ⊔ frameTail 1 d := by
  have le : frameTail 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (initial_tail_compl d).sup_eq_top, inf_top_eq]

theorem isCompl_initialBlock_tail (d : ℕ) : IsCompl (initialBlock p m d) (frameTail 1 d) :=
  initial_tail_compl d

theorem isCompl_line_hyperplane (g : BlockFrame p m) (l : ℕ) : IsCompl (.span _ {frameVector g l}) (frameHyperplane g l) := by
  simpa only [frameHyperplane, Set.image_singleton] using FrameBoxes.isCompl_spans g {l}

theorem isCompl_prefix_tail (g : BlockFrame p m) (d : ℕ) : IsCompl (framePrefix g fun _ : Fin d => m + 1) (frameTail g d) :=
  prefix_tail_compl g d

theorem image_one (N : BlockSubmodule p m) : BlockFrame.image 1 N = N :=
  Submodule.map_id N

theorem image_mul (g g' : BlockFrame p m) (N : BlockSubmodule p m) : BlockFrame.image (g * g') N = BlockFrame.image g (BlockFrame.image g' N) :=
  Submodule.map_comp _ _ N

theorem image_sup : BlockFrame.image g (N ⊔ N') = BlockFrame.image g N ⊔ BlockFrame.image g N' := Submodule.map_sup _ _ _
theorem image_inf : BlockFrame.image g (N ⊓ N') = BlockFrame.image g N ⊓ BlockFrame.image g N' := Submodule.map_inf _ g.1.injective
theorem image_bot : BlockFrame.image g (⊥ : BlockSubmodule p m) = ⊥ := Submodule.map_bot _

theorem image_span (s : Set (BlockVector p m)) : BlockFrame.image g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem image_levelSpan (a : BlockVector p m) (i : ℕ) : BlockFrame.image g (levelSpan a i) = levelSpan (g.1 a) i := by
  rw [levelSpan, image_span, Set.image_singleton, map_smul, levelSpan]

theorem image_framePrefix : BlockFrame.image g (framePrefix g' j) = framePrefix (g * g') j := by
  rw [framePrefix, BlockFrame.image, Submodule.map_iSup]
  exact iSup_congr fun l => image_levelSpan _ _

theorem image_frameHyperplane (l : ℕ) : BlockFrame.image g (frameHyperplane g' l) = frameHyperplane (g * g') l := by
  rw [frameHyperplane, image_span, ← Set.image_comp]
  rfl

theorem image_fg_iff : (BlockFrame.image g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← image_one N, ← inv_mul_cancel g, image_mul]
  exact h.map _

theorem image_containsTail_iff : ContainsTail (BlockFrame.image g N) ↔ ContainsTail N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = basisVector l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem Admissible.image (h : Admissible N) (g : BlockFrame p m) : Admissible (BlockFrame.image g N) := h.imp image_fg_iff.2 image_containsTail_iff.2

theorem AvoidsOrContains.image {l : ℕ} (h : AvoidsOrContains g' l N) (g : BlockFrame p m) : AvoidsOrContains (g * g') l (BlockFrame.image g N) := by
  refine h.imp (fun h => ⟨image_fg_iff.2 h.1, ?_⟩) fun h => ⟨image_containsTail_iff.2 h.1, _, h.2, rfl⟩
  rw [← image_frameHyperplane]
  exact Submodule.map_mono h.2

private theorem image_initialBlock_le (h : finiteBasisChanges.SupportedBelow g d) : BlockFrame.image g (initialBlock p m d) ≤ initialBlock p m d := by
  conv_lhs => rw [initialBlock, Finsupp.supported_eq_span_single, image_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eventually_stabilizes_initialBlock (g : BlockFrame p m) : ∀ᶠ d in atTop,
    BlockFrame.image g (initialBlock p m d) = initialBlock p m d ∧ frameTail g d = frameTail 1 d ∧ (framePrefix g fun _ : Fin d => m + 1) = initialBlock p m d := by
  filter_upwards [finiteBasisChanges.eventually_supportedBelow g, finiteBasisChanges.eventually_supportedBelow g⁻¹] with d h h'
  have stable : BlockFrame.image g (initialBlock p m d) = initialBlock p m d := by
    refine le_antisymm (image_initialBlock_le h) ?_
    conv_lhs => rw [← image_one (initialBlock p m d), ← mul_inv_cancel g, image_mul]
    exact Submodule.map_mono (image_initialBlock_le h')
  refine ⟨stable, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← stable, initialBlock_eq_prefix, image_framePrefix, mul_one]

theorem levelSpan_full (a : BlockVector p m) : levelSpan a (m + 1) = .span _ {a} := by simp [levelSpan]
theorem levelSpan_zero (a : BlockVector p m) : levelSpan a 0 = ⊥ := by
  rw [levelSpan, FrameBoxes.pow_eq_zero_of_ge (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem levelSpan_mono (a : BlockVector p m) {i i' : ℕ} (h : i ≤ i') : levelSpan a i ≤ levelSpan a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [levelSpan, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem reduce_frameVector_ne_zero (g : BlockFrame p m) (l : ℕ) : reduceModPrime (frameVector g l) ≠ 0 := fun zero => by
  have hzero : (p : ZMod (p ^ (m + 1))) ^ m • frameVector g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := FrameBoxes.digit_zero_eq_zero_iff.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, FrameBoxes.pow_eq_zero_of_ge le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hzero
  exact FrameBoxes.pow_ne_zero_of_le le_rfl hzero

/-- P.M07926:275–278 is needed only for one vector, here at index 0. -/
theorem isFrameVector_iff_reduce_ne_zero {a : BlockVector p m} : IsFrameVector a ↔ reduceModPrime a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ reduce_frameVector_ne_zero g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := extend_single_vector (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem isFrameVector_frameVector (g : BlockFrame p m) (l : ℕ) : IsFrameVector (frameVector g l) :=
  isFrameVector_iff_reduce_ne_zero.2 (reduce_frameVector_ne_zero g l)

-- Retain the source bound for callers even though the test itself is valid without it.
theorem mem_framePrefix (_hj : ∀ l, j l ≤ m + 1) {a : BlockVector p m} : a ∈ framePrefix g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [FrameBoxes.framePrefix_eq_box, FrameBoxes.mem_divisibilityBox]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), FrameBoxes.full_pow_dvd_iff] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, FrameBoxes.full_pow_dvd_iff] using h.2 l (not_lt.1 hl)

theorem levelSpan_le_framePrefix (hj : ∀ l, j l ≤ m + 1) {a : BlockVector p m} {i : ℕ} (hi : i ≤ m + 1) : levelSpan a i ≤ framePrefix g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [levelSpan, Submodule.span_singleton_le_iff_mem, mem_framePrefix hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [FrameBoxes.pow_dvd_pow_mul_iff (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← FrameBoxes.full_pow_dvd_iff, FrameBoxes.pow_dvd_pow_mul_iff le_rfl, Nat.sub_sub_self hi]

theorem extend_prefix_by_zero {d' : ℕ} (h : d ≤ d') :
    framePrefix g j = framePrefix g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [FrameBoxes.framePrefix_eq_box, FrameBoxes.framePrefix_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem extend_prefix_with_tail {d' : ℕ} (h : d ≤ d') : framePrefix g j ⊔ frameTail g d =
    (framePrefix g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ frameTail g d' := by
  rw [FrameBoxes.framePrefix_eq_box, FrameBoxes.framePrefix_eq_box, FrameBoxes.frameTail_eq_box, FrameBoxes.frameTail_eq_box, FrameBoxes.sup_boxes, FrameBoxes.sup_boxes]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem recover_prefix (hj : ∀ l, j l ≤ m + 1) :
    (framePrefix g j ⊔ frameTail g d) ⊓ (framePrefix g fun _ : Fin d => m + 1) = framePrefix g j := by
  have le : framePrefix g j ≤ framePrefix g fun _ : Fin d => m + 1 := iSup_mono fun l => levelSpan_mono _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (prefix_tail_compl g d).symm.inf_eq_bot, sup_bot_eq]

private theorem framePrefix_succ (j : Fin (d + 1) → ℕ) :
    framePrefix g j = (framePrefix g fun l : Fin d => j l.castSucc) ⊔ levelSpan (frameVector g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => levelSpan (frameVector g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => levelSpan (frameVector g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => levelSpan (frameVector g l) (j l)) (Fin.last d)

private theorem framePrefix_two (i i' : ℕ) : framePrefix g ![i, i'] = levelSpan (frameVector g 0) i ⊔ levelSpan (frameVector g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem twistedPlane_eq_prefix (g : BlockFrame p m) (s) : ∃ g' : BlockFrame p m, frameVector g' 0 = frameVector g 0 + s • frameVector g 1 ∧
    (∀ l, l ≠ 0 → frameVector g' l = frameVector g l) ∧ twistedPlane g s = framePrefix g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := FrameBoxes.exists_twisted_frame (p := p) (m := m) s
  have zero' : frameVector (g * t) 0 = frameVector g 0 + s • frameVector g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have offZero : ∀ l, l ≠ 0 → frameVector (g * t) l = frameVector g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', offZero, ?_⟩
  rw [framePrefix_two, levelSpan_full, zero', offZero 1 one_ne_zero, levelSpan, Nat.add_sub_cancel_left, pow_one, twistedPlane, Submodule.span_insert]

theorem plane_eq_prefix (g : BlockFrame p m) : (.span _ {frameVector g 0, frameVector g 1} : BlockSubmodule p m) = framePrefix g ![m + 1, m + 1] := by
  rw [framePrefix_two, levelSpan_full, levelSpan_full, Submodule.span_insert]

/-- The index of A ∩ N in A is finite if A is finite or N contains a tail. -/
theorem relIndex_ne_zero (h : A.FG ∨ ContainsTail N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : BlockSubmodule p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := fg_iff_finite.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : frameTail 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : initialBlock p m d ⊔ N = ⊤ := top_unique ((initial_tail_compl d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (fg_initialBlock d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem logIndex_eq_zero_of_le (h : A ≤ N) : logIndex A N = 0 := by
  rw [logIndex, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem logIndex_inf (A N : BlockSubmodule p m) : logIndex A (A ⊓ N) = logIndex A N := by
  rw [logIndex, logIndex, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem logIndex_sup_left (A N : BlockSubmodule p m) : logIndex (A ⊔ N) N = logIndex A N := by
  rw [logIndex, logIndex, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem logIndex_add {N'' : BlockSubmodule p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ ContainsTail N'') :
    logIndex N N'' = logIndex N N' + logIndex N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := relIndex_ne_zero h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logIndex, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem logIndex_modular (h : N.FG) (h' : N'.FG) : logIndex (N ⊔ N') ⊥ + logIndex (N ⊓ N') ⊥ = logIndex N ⊥ + logIndex N' ⊥ := by
  rw [logIndex_add bot_le le_sup_right (.inl (h.sup h')), logIndex_add (N := N) bot_le inf_le_left (.inl h), logIndex_sup_left,
    logIndex_inf]
  ring

private theorem logIndex_frameVector_span (g : BlockFrame p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : logIndex (levelSpan (frameVector g l) i) ⊥ = i := by
  have span_eq_multiples : ∀ x : BlockVector p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (frameVector g l)) := fun c c' e => by
    have : g.1 (c • basisVector l) = g.1 (c' • basisVector l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (frameVector g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [FrameBoxes.addOrderOf_complementary_pow hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [logIndex, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, levelSpan, span_eq_multiples, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

/-- Split off the last frame coordinate and add its logarithmic size. -/
theorem logIndex_framePrefix (hj : ∀ l, j l ≤ m + 1) : logIndex (framePrefix g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [logIndex_eq_zero_of_le (A := framePrefix g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have lower : (framePrefix g fun l : Fin d => j l.castSucc) ≤ framePrefix g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => levelSpan_mono _ (hj _)
    have high : levelSpan (frameVector g d) (j (Fin.last d)) ≤ frameTail g d :=
      ((levelSpan_mono _ (hj _)).trans (levelSpan_full _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have sumLengths := logIndex_modular (fg_framePrefix g fun l : Fin d => j l.castSucc) (fg_levelSpan (frameVector g d) (j (Fin.last d)))
    rw [((prefix_tail_compl g d).disjoint.mono lower high).eq_bot, logIndex_eq_zero_of_le le_rfl, add_zero, ← framePrefix_succ,
      ih fun l => hj _, logIndex_frameVector_span g d (hj _)] at sumLengths
    rw [sumLengths, Fin.sum_univ_castSucc]

theorem logIndex_levelSpan {a : BlockVector p m} (ha : IsFrameVector a) {i : ℕ} (hi : i ≤ m + 1) : logIndex (levelSpan a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact logIndex_frameVector_span g 0 hi

theorem logIndex_split (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logIndex N A' = logIndex (N ⊓ A) ⊥ ∧ logIndex ⊤ (N ⊔ A') = logIndex A N := by
  constructor
  · have disjointParts : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← logIndex_inf N A']
    conv_lhs => enter [1]; rw [hN]
    rw [logIndex_sup_left, ← logIndex_inf, disjointParts]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, logIndex_sup_left, ← logIndex_inf, meet, logIndex_inf]

end LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
end RationalAbcReading.LocalGeometry
end
