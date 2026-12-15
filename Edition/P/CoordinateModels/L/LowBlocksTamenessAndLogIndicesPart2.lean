/- Reading edition
Studies submodules of p-adic level vectors, characterizing finite generation through low
coordinate blocks, cofiniteness and tameness under the group action, and computing base-p
logarithms of relative indices for spans and diagonals.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
import P.CoordinateModels.D.DivisibilityBoxSubmodulesOverPrimePowersPart2

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates
variable {p m : ℕ}

def low (p m d : ℕ) : Condition p m := Finsupp.supported _ _ (Set.Iio d)

def IsPrimitive2 (a : LevelVector p m) : Prop := ∃ g : LinearGroup p m, PrimeCoordinates.survives g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : Condition p m} {g g' : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ}

private theorem low_eq_span_basisVector (d : ℕ) : low p m d = .span _ (basisVector '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem low_eq_diagonal (d : ℕ) : low p m d = diagonal2 1 fun _ : Fin d => m + 1 := by
  rw [CoordinateBoxes.full_diagonal_eq_initial_span, low_eq_span_basisVector]
  rfl

theorem low_fg (d : ℕ) : (low p m d).FG := by
  rw [low_eq_span_basisVector]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem fg_of_le (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem fg_iff_finite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => fg_of_le (low_fg d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem isCofinite.not_fg (h : isCofinite N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := fg_iff_le_low.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (basisVector l : LevelVector p m) l ≠ 0 by
      simpa using CoordinateBoxes.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem isCofinite.mono (h : isCofinite N) (le : N ≤ N') : isCofinite N' := Eventually.mono h fun _ hl => le hl

theorem isCofinite.inf2 (h : isCofinite N) (h' : isCofinite N') : isCofinite (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem cofinite_top : isCofinite (⊤ : Condition p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem eventually_apply_eq_basisVector (g : LinearGroup p m) : ∀ᶠ l in atTop, PrimeCoordinates.survives g l = basisVector l := g.2

theorem cofinite_tail (g : LinearGroup p m) (d : ℕ) : isCofinite (eventually_low_gap_top g d) := by
  filter_upwards [eventually_apply_eq_basisVector g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem cofinite_hyp (g : LinearGroup p m) (l : ℕ) : isCofinite (hyp g l) := by
  filter_upwards [eventually_apply_eq_basisVector g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem linePoint_fg (a : LevelVector p m) (i : ℕ) : (linearCombo a i).FG := Submodule.fg_span_singleton _

theorem diagonal_fg (g : LinearGroup p m) (j : Fin d → ℕ) : (diagonal2 g j).FG :=
  Submodule.fg_iSup _ fun _ => linePoint_fg _ _

theorem isTame.sup2 (h : isTame N) (h' : isTame N') : isTame (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem isTame.inf2 (h : isTame N) (h' : isTame N') : isTame (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (fg_of_le h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (fg_of_le h' inf_le_right)
    · exact Or.inr (h.inf2 h')

theorem Split2.is_tame (h : Split2 g N) : isTame N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (diagonal_fg g j)
  · exact Or.inr ((cofinite_tail g d).mono le_sup_right)

theorem compatibleAt.is_tame {l : ℕ} (h : compatibleAt g l N) : isTame N := h.imp And.left And.left

theorem isCompl_diagonal_tail (g : LinearGroup p m) (d : ℕ) :
    IsCompl (diagonal2 g fun _ : Fin d => m + 1) (eventually_low_gap_top g d) := by
  rw [CoordinateBoxes.full_diagonal_eq_initial_span, eventually_low_gap_top, ← Set.compl_Iio]
  exact CoordinateBoxes.is_compl_basis_spans g _

theorem isCompl_low_tail (d : ℕ) : IsCompl (low p m d) (eventually_low_gap_top 1 d) := by
  rw [low_eq_diagonal]
  exact isCompl_diagonal_tail 1 d

theorem eq_low_sup_tail (h : ∀ l, d ≤ l → basisVector l ∈ C) : C = C ⊓ low p m d ⊔ eventually_low_gap_top 1 d := by
  have le : eventually_low_gap_top 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (isCompl_low_tail d).sup_eq_top, inf_top_eq]

theorem isCompl_span_hyp (g : LinearGroup p m) (l : ℕ) :
    IsCompl (.span _ {PrimeCoordinates.survives g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using CoordinateBoxes.is_compl_basis_spans g {l}

theorem actOn_one (N : Condition p m) : modularAction 1 N = N := Submodule.map_id N

theorem actOn_mul (g g' : LinearGroup p m) (N : Condition p m) : modularAction (g * g') N = modularAction g (modularAction g' N) :=
  Submodule.map_comp _ _ N

theorem act_sup : modularAction g (N ⊔ N') = modularAction g N ⊔ modularAction g N' := Submodule.map_sup _ _ _

theorem act_inf : modularAction g (N ⊓ N') = modularAction g N ⊓ modularAction g N' := Submodule.map_inf _ g.1.injective

theorem act_bot : modularAction g (⊥ : Condition p m) = ⊥ := Submodule.map_bot _

theorem act_span (s : Set (LevelVector p m)) : modularAction g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem act_linePoint (a : LevelVector p m) (i : ℕ) : modularAction g (linearCombo a i) = linearCombo (g.1 a) i := by
  rw [linearCombo, act_span, Set.image_singleton, linearCombo, map_smul]

theorem act_diagonal : modularAction g (diagonal2 g' j) = diagonal2 (g * g') j := by
  rw [modularAction, diagonal2, Submodule.map_iSup]
  exact iSup_congr fun l => act_linePoint _ _

theorem act_hyp (l : ℕ) : modularAction g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, act_span, Set.image_image]
  rfl

private theorem modular_action_inv_cancel (N : Condition p m) : modularAction g⁻¹ (modularAction g N) = N := by
  rw [← actOn_mul, inv_mul_cancel, actOn_one]

theorem act_fg_iff : (modularAction g N).FG ↔ N.FG :=
  ⟨fun h => modular_action_inv_cancel (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem act_cofinite_iff : isCofinite (modularAction g N) ↔ isCofinite N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, eventually_apply_eq_basisVector g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, eventually_apply_eq_basisVector g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem isTame.modularAction (h : isTame N) (g : LinearGroup p m) : isTame (modularAction g N) := h.imp act_fg_iff.2 act_cofinite_iff.2

theorem compatibleAt.modularAction {l : ℕ} (h : compatibleAt g' l N) (g : LinearGroup p m) : compatibleAt (g * g') l (modularAction g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨act_fg_iff.2 hf, act_hyp (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨act_cofinite_iff.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem act_low_le (h : finitaryLinearGroup.Support2 g d) : modularAction g (low p m d) ≤ low p m d := by
  rw [low_eq_span_basisVector, act_span, Submodule.span_le, Set.image_image, ← low_eq_span_basisVector]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem eventually_act_low (g : LinearGroup p m) : ∀ᶠ d in atTop,
    modularAction g (low p m d) = low p m d ∧ eventually_low_gap_top g d = eventually_low_gap_top 1 d ∧
      (diagonal2 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, finitaryLinearGroup.eventually_supportedOn g⁻¹] with d h h'
  have keep : modularAction g (low p m d) = low p m d := le_antisymm (act_low_le h) <| calc
    low p m d = modularAction g (modularAction g⁻¹ (low p m d)) := by rw [← actOn_mul, mul_inv_cancel, actOn_one]
    _ ≤ modularAction g (low p m d) := Submodule.map_mono (act_low_le h')
  refine ⟨keep, ?_, ?_⟩
  · rw [eventually_low_gap_top, eventually_low_gap_top]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [CoordinateBoxes.full_diagonal_eq_initial_span, ← keep, low_eq_span_basisVector, act_span, Set.image_image]

theorem linePoint_full (a : LevelVector p m) : linearCombo a (m + 1) = .span _ {a} := by simp [linearCombo]

theorem linear_combo_zero (a : LevelVector p m) : linearCombo a 0 = ⊥ := by
  rw [linearCombo, Nat.sub_zero, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem linePoint_mono (a : LevelVector p m) {i i' : ℕ} (h : i ≤ i') : linearCombo a i ≤ linearCombo a i' := by
  rw [linearCombo, linearCombo, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem reduce_basis_ne_zero (g : LinearGroup p m) (l : ℕ) : reduceCoeffs (PrimeCoordinates.survives g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • PrimeCoordinates.survives g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := CoordinateBoxes.zeroth_digit_eq_zero_iff_dvd.1 (by simpa [reduceCoeffs] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact CoordinateBoxes.prime_pow_ne_zero_of_le le_rfl hz

theorem isPrimitive_iff {a : LevelVector p m} : IsPrimitive2 a ↔ reduceCoeffs a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ reduce_basis_ne_zero g 0, fun ha => (exists_uniform_realization ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem basis_isPrimitive (g : LinearGroup p m) (l : ℕ) : IsPrimitive2 (PrimeCoordinates.survives g l) := isPrimitive_iff.2 (reduce_basis_ne_zero g l)

set_option linter.unusedVariables false in
theorem mem_diagonal_iff (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} : a ∈ diagonal2 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.mem_box_iff_dvd]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact CoordinateBoxes.modulus_pow_dvd_iff_zero.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem linePoint_le_diagonal_iff (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} {i : ℕ} (hi : i ≤ m + 1) :
    linearCombo a i ≤ diagonal2 g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [linearCombo, Submodule.span_singleton_le_iff_mem, mem_diagonal_iff hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [CoordinateBoxes.prime_pow_dvd_pow_mul_iff (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← CoordinateBoxes.modulus_pow_dvd_iff_zero, CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem diagonal_pad_zero {d' : ℕ} (h : d ≤ d') :
    diagonal2 g j = diagonal2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem diagonal_tail_pad {d' : ℕ} (h : d ≤ d') : diagonal2 g j ⊔ eventually_low_gap_top g d =
    (diagonal2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ eventually_low_gap_top g d' := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.tail_span_eq_box, CoordinateBoxes.tail_span_eq_box,
    CoordinateBoxes.box_sup_box, CoordinateBoxes.box_sup_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem diagonal_tail_inf (hj : ∀ l, j l ≤ m + 1) :
    (diagonal2 g j ⊔ eventually_low_gap_top g d) ⊓ (diagonal2 g fun _ : Fin d => m + 1) = diagonal2 g j := by
  rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.tail_span_eq_box, CoordinateBoxes.box_sup_box, CoordinateBoxes.box_inf_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem diagonal_pair (i i' : ℕ) :
    diagonal2 g ![i, i'] = linearCombo (PrimeCoordinates.survives g 0) i ⊔ linearCombo (PrimeCoordinates.survives g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem exists_shear_diagonal (g : LinearGroup p m) (s) : ∃ g' : LinearGroup p m,
    PrimeCoordinates.survives g' 0 = PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1 ∧
      (∀ l, l ≠ 0 → PrimeCoordinates.survives g' l = PrimeCoordinates.survives g l) ∧ skewLattice g s = diagonal2 g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := CoordinateBoxes.exists_move_weighted_copies (p := p) (m := m) s
  have e0 : PrimeCoordinates.survives (g * t) 0 = PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1 := by
    change g.1 (PrimeCoordinates.survives t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [diagonal_pair, linePoint_full, linearCombo, e0,
    show PrimeCoordinates.survives (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    skewLattice, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem span_two_eq_diagonal (g : LinearGroup p m) :
    (.span _ {PrimeCoordinates.survives g 0, PrimeCoordinates.survives g 1} : Condition p m) = diagonal2 g ![m + 1, m + 1] := by
  rw [diagonal_pair, linePoint_full, linePoint_full, Submodule.span_insert]

private theorem inf_toAddSubgroup (A N : Condition p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem relIndex_ne_zero_of_fg (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := fg_iff_finite.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem relIndex_ne_zero2 (h : A.FG ∨ isCofinite N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact relIndex_ne_zero_of_fg h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : eventually_low_gap_top (1 : LinearGroup p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (isCompl_low_tail d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact relIndex_ne_zero_of_fg (low_fg d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem logIndex_eq_zero_of_le (h : A ≤ N) : logRelIndex A N = 0 := by
  rw [logRelIndex, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem logIndex_inf (A N : Condition p m) : logRelIndex A (A ⊓ N) = logRelIndex A N := by
  rw [logRelIndex, logRelIndex, inf_toAddSubgroup, AddSubgroup.inf_relIndex_left]

theorem logIndex_sup (A N : Condition p m) : logRelIndex (A ⊔ N) N = logRelIndex A N := by
  rw [logRelIndex, logRelIndex, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem nat_cast_real_ne_zero {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem logIndex_tower {N'' : Condition p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ isCofinite N'') :
    logRelIndex N N'' = logRelIndex N N' + logRelIndex N' N'' := by
  have a := relIndex_ne_zero2 (A := N') (N := N'') (h.imp (fg_of_le · h₂) id)
  have b := relIndex_ne_zero2 (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [logRelIndex, logRelIndex, logRelIndex, ← e, Nat.cast_mul,
    Real.logb_mul (nat_cast_real_ne_zero a) (nat_cast_real_ne_zero b), add_comm]

private theorem logRelIndex_bot_eq_logb_card (A : Condition p m) : logRelIndex A ⊥ = Real.logb p (Nat.card A) := by
  rw [logRelIndex, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem logIndex_sup_inf (h : N.FG) (h' : N'.FG) :
    logRelIndex (N ⊔ N') ⊥ + logRelIndex (N ⊓ N') ⊥ = logRelIndex N ⊥ + logRelIndex N' ⊥ := by
  rw [logIndex_tower (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    logIndex_tower (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', logIndex_sup,
    inf_comm N N', logIndex_inf]
  ring

private theorem logIndex_basis_line (g : LinearGroup p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    logRelIndex (linearCombo (PrimeCoordinates.survives g l) i) ⊥ = i := by
  have e : (linearCombo (PrimeCoordinates.survives g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeCoordinates.survives g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeCoordinates.survives g l) = p ^ i := by
    rw [← CoordinateBoxes.add_order_complementary_prime_pow (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeCoordinates.survives g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [logRelIndex_bot_eq_logb_card]
  change Real.logb p (Nat.card (linearCombo _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem logIndex_diagonal (hj : ∀ l, j l ≤ m + 1) : logRelIndex (diagonal2 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show diagonal2 g j = ⊥ from iSup_of_empty _, logIndex_eq_zero_of_le le_rfl]; simp
  | succ d ih =>
    set A := diagonal2 g fun l : Fin d => j l.castSucc
    set B := linearCombo (PrimeCoordinates.survives g d) (j (Fin.last d))
    have e : diagonal2 g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ diagonal2 g fun _ : Fin d => m + 1 := by
      change diagonal2 g (fun l : Fin d => j l.castSucc) ≤ _
      rw [CoordinateBoxes.diagonal_eq_box, CoordinateBoxes.diagonal_eq_box]
      exact CoordinateBoxes.box_antitone fun l => by split_ifs <;> omega
    have hDisjoint7 : A ⊓ B = ⊥ := eq_bot_iff.2 <| (isCompl_diagonal_tail g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := logIndex_sup_inf (N := A) (N' := B) (diagonal_fg g _) (linePoint_fg _ _)
    rw [← e, hDisjoint7, logIndex_eq_zero_of_le le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← logIndex_basis_line g d (hj _)]

theorem logIndex_primitive_line {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) : logRelIndex (linearCombo a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact logIndex_basis_line g 0 hi

theorem logIndex_isCompl (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logRelIndex N A' = logRelIndex (N ⊓ A) ⊥ ∧ logRelIndex ⊤ (N ⊔ A') = logRelIndex A N := by
  have hDisjoint7 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← logIndex_inf N A']
    nth_rw 1 [hN]
    rw [logIndex_sup, ← logIndex_inf, hDisjoint7]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      logIndex_sup, ← logIndex_inf, key, logIndex_inf]

end AuxiliaryTheory.CoordinateModels
