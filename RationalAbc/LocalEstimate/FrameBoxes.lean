import RationalAbc.LocalEstimate.FrameCoordinates

/-!
# Coordinate divisibility in a frame

Project 11, P.M91774. In the ring ℤ/(p^(m+1)), the ideal (p^e) is the
whole ring at e = 0 and vanishes for e ≥ m+1. In a fixed frame, prescribing
one such ideal per coordinate gives a submodule. These boxes are ordered
oppositely to the exponents, so join takes minima and meet takes maxima.
For example, setting the exponents to 0 on S and m+1 off S gives exactly
the span of the frame vectors indexed by S.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.FrameBoxes
variable {p m : ℕ} [Fact p.Prime]

theorem pow_eq_zero_of_ge {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem full_pow_dvd_iff {c : ZMod (p ^ (m + 1))} : (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  rw [pow_eq_zero_of_ge le_rfl, zero_dvd_iff]

theorem pow_dvd_natCast_iff {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  have := residueAt_eq_iff h (v : ZMod (p ^ (m + 1))) 0
  rw [sub_zero, residueAt_castHom h, residueAt_castHom h, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact this.symm

theorem pow_dvd_pow_mul_iff {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔ (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [← Nat.cast_pow p b, ← Nat.cast_mul, pow_dvd_natCast_iff h, pow_dvd_natCast_iff ((Nat.sub_le a b).trans h)]
  rcases le_total a b with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero]
    exact iff_of_true ((pow_dvd_pow p le).mul_right v) (one_dvd v)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos b)]

theorem pow_ne_zero_of_le {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using pow_ne_zero_of_le (p := p) (Nat.zero_le m)

theorem digit_zero_eq_zero_iff {c : ZMod (p ^ (m + 1))} : residueDigit p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have := pow_dvd_natCast_iff (p := p) (a := 1) (Nat.le_add_left 1 m) c.val
  rw [pow_one, pow_one, ZMod.natCast_zmod_val] at this
  rw [residueDigit, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff, this]

theorem addOrderOf_complementary_pow {i : ℕ} (hi : i ≤ m + 1) : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_pos pos _).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) pos, Nat.sub_sub_self hi]

/-- A vector belongs when its l-th coordinate in the frame is divisible by p^(e l). -/
def divisibilityBox (g : BlockFrame p m) (e : ℕ → ℕ) : BlockSubmodule p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : BlockFrame p m} {e e' : ℕ → ℕ} {N : BlockSubmodule p m}

theorem mem_divisibilityBox {a : BlockVector p m} : a ∈ divisibilityBox g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l := Iff.rfl

theorem smul_frameVector_mem {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • frameVector g l ∈ divisibilityBox g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases eq_or_ne k l with rfl | ne
  · rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ne]
    exact dvd_zero _

theorem expand_in_frame (g : BlockFrame p m) (a : BlockVector p m) : a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • frameVector g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Powers beyond m give zero vectors, so no hypothesis is needed there. -/
theorem divisibilityBox_le_of_generators (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • frameVector g l ∈ N) : divisibilityBox g e ≤ N := fun a ha => by
  rw [expand_in_frame g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := ha l
  rw [hc, mul_comm, mul_smul]
  rcases le_or_gt (e l) m with le | lt
  · exact N.smul_mem c (h l le)
  · rw [pow_eq_zero_of_ge lt, zero_smul, smul_zero]
    exact N.zero_mem

theorem antitone_boxes (h : ∀ l, e' l ≤ e l) : divisibilityBox g e ≤ divisibilityBox g e' := fun _ ha l => (pow_dvd_pow _ (h l)).trans (ha l)

theorem sup_boxes : divisibilityBox g e ⊔ divisibilityBox g e' = divisibilityBox g fun l => min (e l) (e' l) := by
  refine le_antisymm (sup_le (antitone_boxes fun _ => min_le_left _ _) (antitone_boxes fun _ => min_le_right _ _))
    (divisibilityBox_le_of_generators fun l _ => ?_)
  rcases le_total (e l) (e' l) with le | le
  · exact Submodule.mem_sup_left (smul_frameVector_mem (by rw [min_eq_left le]))
  · exact Submodule.mem_sup_right (smul_frameVector_mem (by rw [min_eq_right le]))

theorem inf_boxes : divisibilityBox g e ⊓ divisibilityBox g e' = divisibilityBox g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (antitone_boxes fun _ => le_max_left _ _) (antitone_boxes fun _ => le_max_right _ _))
  rcases le_total (e l) (e' l) with le | le
  · simpa only [max_eq_right le] using ha.2 l
  · simpa only [max_eq_left le] using ha.1 l

theorem box_zero (g : BlockFrame p m) : divisibilityBox g (fun _ => 0) = ⊤ := top_unique fun _ _ _ => by simp

theorem box_full (g : BlockFrame p m) : divisibilityBox g (fun _ => m + 1) = ⊥ := bot_unique (divisibilityBox_le_of_generators fun _ h => by omega)

open Classical in
theorem span_eq_box (g : BlockFrame p m) (S : Set ℕ) :
    (.span _ (frameVector g '' S) : BlockSubmodule p m) = divisibilityBox g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (divisibilityBox_le_of_generators fun l hl => ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have : (1 : ZMod (p ^ (m + 1))) • frameVector g l ∈ divisibilityBox g fun l => if l ∈ S then 0 else m + 1 :=
      smul_frameVector_mem (by rw [ite_eq_left hl, pow_zero])
    rwa [one_smul] at this
  · have mem : l ∈ S := by
      by_contra not
      rw [ite_eq_right not] at hl
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem, rfl⟩)

theorem isCompl_spans (g : BlockFrame p m) (S : Set ℕ) :
    IsCompl (.span _ (frameVector g '' S) : BlockSubmodule p m) (.span _ (frameVector g '' Sᶜ)) := by
  rw [span_eq_box, span_eq_box, isCompl_iff, disjoint_iff, codisjoint_iff, inf_boxes, sup_boxes, ← box_full g,
    ← box_zero g]
  constructor <;> refine congrArg _ (funext fun l => ?_) <;> by_cases hl : l ∈ S <;> simp [hl]

theorem frameTail_eq_box (g : BlockFrame p m) (d : ℕ) : frameTail g d = divisibilityBox g fun l => if l < d then m + 1 else 0 := by
  rw [frameTail, span_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem framePrefix_eq_box (g : BlockFrame p m) {d : ℕ} (j : Fin d → ℕ) :
    framePrefix g j = divisibilityBox g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (divisibilityBox_le_of_generators fun l hl => ?_)
  · exact smul_frameVector_mem (by rw [dite_eq_left l.2])
  · have lt : l < d := by
      by_contra not
      rw [dite_eq_right not] at hl
      omega
    rw [dite_eq_left lt]
    exact Submodule.mem_iSup_of_mem (⟨l, lt⟩ : Fin d) (Submodule.mem_span_singleton_self _)

theorem full_prefix_eq_span (g : BlockFrame p m) (d : ℕ) :
    (framePrefix g fun _ : Fin d => m + 1) = .span _ (frameVector g '' Set.Iio d) := by
  rw [framePrefix_eq_box, span_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem exists_twisted_frame (s : ZMod (p ^ (m + 1))) :
    ∃ t : BlockFrame p m, frameVector t 0 = basisVector 0 + s • basisVector 1 ∧ ∀ l, l ≠ 0 → frameVector t l = basisVector l := by
  let u : ZMod (p ^ (m + 1)) → BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m := fun c =>
    LinearMap.id + (Finsupp.lapply 0).smulRight (c • basisVector 1)
  have shear_apply : ∀ c a, u c a = a + a 0 • c • basisVector 1 := fun _ _ => rfl
  have inv : ∀ c, (u c).comp (u (-c)) = LinearMap.id := fun c => LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, shear_apply, shear_apply]
    simp
  have inv' : (u (-s)).comp (u s) = LinearMap.id := by simpa using inv (-s)
  have off : ∀ l, l ≠ 0 → u s (basisVector l) = basisVector l := fun l hl => by
    rw [shear_apply, Finsupp.single_eq_of_ne hl.symm, zero_smul, add_zero]
  refine ⟨⟨LinearEquiv.ofLinearMap (u s) (u (-s)) (inv s) inv', ?_⟩, ?_, off⟩
  · exact (Filter.eventually_ne_atTop 0).mono off
  · change u s (basisVector 0) = _
    rw [shear_apply, Finsupp.single_eq_same, one_smul]

end LinearSystems.Coordinates.GaussianGrid.FrameBoxes
end RationalAbcReading.LocalGeometry
end
