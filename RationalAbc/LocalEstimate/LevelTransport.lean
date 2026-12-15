import RationalAbc.LocalEstimate.AxisLift
import RationalAbc.LocalEstimate.WeightRestriction

/-!
# Lift the comparison of two slopes to every level

Archive P.M35835. Start from two level-zero inputs in P.M82057:22–30.
The first is regularity at any unit slope. The second compares slopes
−1 and 1 for every pair of units whose sum is one. We state the two
inputs separately.

Use spare axes c,d to copy a level-zero span into axes a,b. The combined
weight on a,c commutes with the copying operation. By regularity one may
replace the corresponding torus by the single-axis torus up to a uniform
step error. The join and intersection formulas from AxisLift leave two
additional terms in the estimate. Cancel the full spare plane using its
opposite pair, then remove the scaled plane by the frame extension law.
-/

noncomputable section
open RationalAbcReading.Lifts Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule ValuedSpace

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops)

namespace WeightedFrame

-- P.M82057:17–21
def slopeTest (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ)
    (t : (PrimeFieldClosure p)ˣ) : Ω.UnitFiltration :=
  unitAction ((X.singlePair a).torus p D t)⁻¹ • X.assign (twoLevelSpan i a b s)

def SlopeComparison (i a b : ℕ) : Prop :=
  UniformStepError p (ι := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ //
      (q.1 : PrimeFieldClosure p) + q.2 = 1})
    (fun D q => X.actionHom (BlockFrame.shear a (basisVector b)) • X.slopeTest i a b (-1) D q.1.1)
    fun D q => X.slopeTest i a b 1 D q.1.2

def RegularSlopes : Prop :=
  ∀ {a b : ℕ}, a ≠ b → ∀ {s : ZMod (p ^ (m + 1))}, IsUnit s →
    X.RegularAt (Finsupp.single a 1) (twoLevelSpan 0 a b s)

def BaseComparison : Prop := ∀ {a b : ℕ}, a ≠ b → X.SlopeComparison 0 a b

end WeightedFrame

namespace AxisLift
variable {ι : Type} {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : BlockSubmodule p m}
    {s q : ZMod (p ^ (m + 1))} (regular : X.RegularSlopes) (base : X.BaseComparison)

theorem torus_fixes {n : OppositePair Ω} {y : Ω.UnitFiltration} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : unitAction (n.torus p D t) • y = y :=
  unitAction_eq_of_stable fun a => OppositePair.spectralEval_stable (h a) _

theorem inverse_torus_fixes {n : OppositePair Ω} {y : Ω.UnitFiltration} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : unitAction (n.torus p D t)⁻¹ • y = y := by
  rw [← map_inv, torus_fixes h]

theorem action_inverse_torus (g : BlockFrame p m) (n : OppositePair Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.UnitFiltration) :
    X.actionHom g • unitAction (n.torus p D t)⁻¹ • y = unitAction ((X.transport g n).torus p D t)⁻¹ • X.actionHom g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.action_torus, mul_smul]

theorem commute_inverse_torus {g : BlockFrame p m} (h : CarriesWeights g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.UnitFiltration) :
    X.actionHom g • unitAction ((X.weightPair k).torus p D t)⁻¹ • y = unitAction ((X.weightPair k).torus p D t)⁻¹ • X.actionHom g • y := by
  rw [action_inverse_torus, X.transport_weightPair h]

theorem carries_mul {g g' : BlockFrame p m} (h : CarriesWeights g k k) (h' : CarriesWeights g' k k) : CarriesWeights (g * g') k k := fun w => by
  rw [image_mul, h' w, h w]

abbrev diagonalWeight (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem copyPair_carries (h : FourDistinct a b c d) : CarriesWeights (copyPair q a b c d) (diagonalWeight a c) (diagonalWeight a c) :=
  carries_mul (shear_carries_equal_weights (by simp [h.ac, h.ac.symm]) q)
    (shear_carries_equal_weights (by simp [h.ab.symm, h.bc, h.ad.symm, h.cd.symm]) q)

include regular in
theorem regular_slope (h : a ≠ b) (hs : IsUnit s) : X.RegularAt (Finsupp.single a 1) (twoLevelSpan i a b s) := by
  obtain ⟨c, d, h⟩ := exists_four_distinct h
  have f₀ : X.RegularAt (diagonalWeight a c) (twoLevelSpan 0 c d s) := .add
    (.of_graded (.inl (twoLevelSpan_fg _ _ _ _)) (graded_single_of_off (twoLevelSpan_off h.ac h.ad))) (regular h.cd hs)
  have f₁ := f₀.map (copyPair_carries (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (twoLevelSpan_fg _ _ _ _))
  have fg := (image_fg_iff (g := copyPair ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (twoLevelSpan_fg 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((diagonalWeight a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [erase_copyPair h, e] at f₂

def diagonalTest (a c : ℕ) (N : BlockSubmodule p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.UnitFiltration := unitAction ((X.weightPair (diagonalWeight a c)).torus p D t)⁻¹ • X.assign N

include regular in
theorem diagonal_to_single (h : FourDistinct a b c d) (hs : IsUnit s) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformStepError p (fun D x => diagonalTest X a c (twoLevelSpan i a b s) D (t x)) fun D x => X.slopeTest i a b s D (t x) := by
  have k : (X.weightPair (Finsupp.single c 1)).CancelsOnSteps (X.assign (twoLevelSpan i a b s)) :=
    X.cancels_of_graded (.inl (twoLevelSpan_fg _ _ _ _)) (graded_single_of_off (twoLevelSpan_off h.ac.symm h.bc.symm))
  have := WeightedFrame.torus_add_error ((regular_slope X regular (i := i) h.ab hs).constant_family ι) (UniformPeriodicBound.of_cancels fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, torus_fixes k] at this
  simp only [map_inv (OppositePair.torus _ _ _)] at this
  exact this

theorem second_shear_trivial (h : FourDistinct a b c d) (t : (PrimeFieldClosure p)ˣ) :
    X.actionHom (BlockFrame.shear a (basisVector b) * BlockFrame.shear c (basisVector d)) • X.slopeTest i a b s D t = X.actionHom (BlockFrame.shear a (basisVector b)) • X.slopeTest i a b s D t := by
  have g : CarriesWeights (BlockFrame.shear c (basisVector d : BlockVector p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using shear_carries_equal_weights (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, WeightedFrame.slopeTest, WeightedFrame.singlePair, commute_inverse_torus X g, X.action_assign _ (.inl (twoLevelSpan_fg _ _ _ _)),
    image_shear_of_off _ (twoLevelSpan_off h.ac.symm h.bc.symm)]

abbrev PartitionOfOne (p : ℕ) [Fact p.Prime] : Type := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1}

include regular base in
theorem copy_comparison (h : FourDistinct a b c d) : UniformStepError p (ι := PartitionOfOne p)
    (fun D x => X.actionHom (BlockFrame.shear a (basisVector b) * BlockFrame.shear c (basisVector d)) • diagonalTest X a c (BlockFrame.image (copyPair q a b c d) (twoLevelSpan 0 c d (-1))) D x.1.1)
    fun D x => diagonalTest X a c (BlockFrame.image (copyPair q a b c d) (twoLevelSpan 0 c d 1)) D x.1.2 := by
  have comm : BlockFrame.shear a (basisVector b) * BlockFrame.shear c (basisVector d) = BlockFrame.shear c (basisVector d) * BlockFrame.shear a (basisVector b : BlockVector p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [frame_mul_apply, BlockFrame.shear_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.bc.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have atZero : UniformStepError p (ι := PartitionOfOne p)
      (fun D x => X.actionHom (BlockFrame.shear c (basisVector d) * BlockFrame.shear a (basisVector b)) • diagonalTest X c a (twoLevelSpan 0 c d (-1)) D x.1.1)
      fun D x => diagonalTest X c a (twoLevelSpan 0 c d 1) D x.1.2 := by
    refine ((diagonal_to_single X regular h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [second_shear_trivial X h.symm]
    exact (base h.cd).trans (diagonal_to_single X regular h.symm isUnit_one _).symm
  have move : ∀ s D t, diagonalTest X a c (BlockFrame.image (copyPair q a b c d) (twoLevelSpan 0 c d s)) D t =
      X.actionHom (copyPair q a b c d) • diagonalTest X c a (twoLevelSpan 0 c d s) D t := fun s D t => by
    rw [diagonalTest, diagonalTest, show diagonalWeight c a = diagonalWeight a c from add_comm _ _, commute_inverse_torus X (copyPair_carries h),
      X.action_assign _ (.inl (twoLevelSpan_fg _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, shear_pair_commutes h]
  simp only [map_mul X.actionHom (copyPair q a b c d), mul_smul, comm]
  exact atZero.smul fun _ _ => X.actionHom (copyPair q a b c d)

theorem add_spare_plane (h : FourDistinct a b c d) (hi : i ≤ m) (t : (PrimeFieldClosure p)ˣ) :
    diagonalTest X a c (BlockFrame.image (copyPair ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twoLevelSpan 0 c d s)) D t ⊞₂ X.assign (scaledPlane 1 c d) =
      diagonalTest X a c (twoLevelSpan i a b s) D t ⊞₂ X.assign (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.assign (scaledPlane 1 c d) := by
  have fix : ∀ q, unitAction ((X.weightPair (diagonalWeight a c)).torus p D t)⁻¹ • X.assign (scaledPlane q c d) = X.assign (scaledPlane q c d) := fun q =>
    inverse_torus_fixes (X.cancels_of_graded (.inl scaledPlane_fg) (graded_scaledPlane _)) D t
  have disjointAxes : Disjoint (twoLevelSpan i a b s) (scaledPlane ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (plane_complement h.cd).disjoint.symm.mono
      (le_inf (twoLevelSpan_off h.ac.symm h.bc.symm) (twoLevelSpan_off h.ad.symm h.bd.symm)) scaledPlane_le_plane
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), diagonalTest, diagonalTest, ← valuePreservingAutos.smul_box, ← valuePreservingAutos.smul_box, ← valuePreservingAutos.smul_box,
    ← X.assign_sup (.inl (twoLevelSpan_fg _ _ _ _)) (.inl scaledPlane_fg) disjointAxes,
    X.laws.modular _ _ (.inl (image_fg_iff.2 (twoLevelSpan_fg _ _ _ _))) (.inl scaledPlane_fg),
    X.laws.modular (_ ⊔ _) _ (.inl ((twoLevelSpan_fg _ _ _ _).sup scaledPlane_fg)) (.inl scaledPlane_fg), image_sup_plane h, image_inf_plane h hi, joined_inf_plane h,
    sup_assoc, sup_eq_right.2 scaledPlane_le_plane]

theorem shears_fix_plane (h : FourDistinct a b c d) : X.actionHom (BlockFrame.shear a (basisVector b) * BlockFrame.shear c (basisVector d)) • X.assign (scaledPlane q c d) = X.assign (scaledPlane q c d) := by
  rw [X.action_assign _ (.inl scaledPlane_fg), image_mul, image_shear_scaledPlane h.cd, image_shear_of_off _ (scaledPlane_off h.ac h.ad)]

include regular base in
theorem comparison_with_planes (h : FourDistinct a b c d) (hi : i ≤ m) : UniformStepError p (ι := PartitionOfOne p)
    (fun D x => X.actionHom (BlockFrame.shear a (basisVector b)) • X.slopeTest i a b (-1) D x.1.1 ⊞₂ X.assign (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.assign (scaledPlane 1 c d))
    fun D x => X.slopeTest i a b 1 D x.1.2 ⊞₂ X.assign (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.assign (scaledPlane 1 c d) := by
  have r := (copy_comparison X regular base (q := p ^ i) h).box (UniformStepError.refl fun _ _ => X.assign (scaledPlane 1 c d))
  conv at r => enter [2, D, x]; rw [← shears_fix_plane X h, ← valuePreservingAutos.smul_box]
  simp only [add_spare_plane X h hi, valuePreservingAutos.smul_box, shears_fix_plane X h] at r
  have l := (diagonal_to_single X regular (i := i) h isUnit_one.neg fun x : PartitionOfOne p => x.1.1).smul
    fun _ _ => X.actionHom (BlockFrame.shear a (basisVector b) * BlockFrame.shear c (basisVector d))
  simp only [second_shear_trivial X h] at l
  exact ((l.symm.box (.refl _)).box (.refl _)).trans
    (r.trans (((diagonal_to_single X regular h isUnit_one _).box (.refl _)).box (.refl _)))

def OffPlaneTest (a c d : ℕ) (x : Ω.UnitFiltration) : Prop := ∃ (A B : BlockSubmodule p m) (n : OppositePair Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
  (A.FG ∧ A ≤ frameHyperplane 1 c ⊓ frameHyperplane 1 d) ∧ (B.FG ∧ B ≤ frameHyperplane 1 c ⊓ frameHyperplane 1 d) ∧ n.up = X.assign A ∧ n.down = X.assign (frameHyperplane 1 a) ∧
    x = unitAction (n.torus p D t)⁻¹ • X.assign B

theorem slopeTest_off (h : FourDistinct a b c d) (t : (PrimeFieldClosure p)ˣ) : OffPlaneTest X a c d (X.slopeTest i a b s D t) :=
  ⟨_, _, X.singlePair a, D, t, ⟨vectorSpan_fg _, le_inf (vectorSpan_off (by simp [h.ac.symm])) (vectorSpan_off (by simp [h.ad.symm]))⟩,
    ⟨twoLevelSpan_fg _ _ _ _, le_inf (twoLevelSpan_off h.ac.symm h.bc.symm) (twoLevelSpan_off h.ad.symm h.bd.symm)⟩,
    X.singlePair_up a, X.singlePair_down a, rfl⟩

theorem sheared_slopeTest_off (h : FourDistinct a b c d) (t : (PrimeFieldClosure p)ˣ) : OffPlaneTest X a c d (X.actionHom (BlockFrame.shear a (basisVector b)) • X.slopeTest i a b s D t) := by
  refine ⟨BlockFrame.image (BlockFrame.shear a (basisVector b)) (vectorSpan (basisVector a)), twoLevelSpan i a b (s + 1), X.transport (BlockFrame.shear a (basisVector b)) (X.singlePair a), D, t,
    ⟨image_fg_iff.2 (vectorSpan_fg _), ?_⟩,
    ⟨twoLevelSpan_fg _ _ _ _, le_inf (twoLevelSpan_off h.ac.symm h.bc.symm) (twoLevelSpan_off h.ad.symm h.bd.symm)⟩, ?_, ?_, ?_⟩
  · rw [image_vectorSpan, BlockFrame.shear_apply]
    exact le_inf (vectorSpan_off (by simp [h.ac.symm, h.bc.symm]))
      (vectorSpan_off (by simp [h.ad.symm, h.bd.symm]))
  · rw [← X.action_assign _ (.inl (vectorSpan_fg _)), ← X.singlePair_up] <;> rfl
  · rw [← image_shear_of_off (basisVector b) (le_refl (frameHyperplane 1 a)), ← X.action_assign _ (.inr (frameHyperplane_containsTail _ _)), show frameHyperplane (1 : BlockFrame p m) a = hyperplane p m a from rfl, ← X.singlePair_down] <;> rfl
  · rw [WeightedFrame.slopeTest, action_inverse_torus, X.action_assign _ (.inl (twoLevelSpan_fg _ _ _ _)), ← shear_add_slope h.ab, one_smul]

variable {X} {x : Ω.UnitFiltration}

theorem complement_containsTail : ContainsTail (frameHyperplane 1 c ⊓ frameHyperplane 1 d : BlockSubmodule p m) := (frameHyperplane_containsTail _ _).inf (frameHyperplane_containsTail _ _)

theorem OffPlaneTest.cancels (h : FourDistinct a b c d) (hx : OffPlaneTest X a c d x) :
    (X.complementaryPair scaledPlane_fg complement_containsTail (plane_complement h.cd)).CancelsOnSteps x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, down, rfl⟩ := hx
  have le := fun {N} => X.laws.toBlockLaws.cancels_of_le (N := N) scaledPlane_fg complement_containsTail (plane_complement h.cd)
  refine OppositePair.CommutesWith.cancelsOnSteps_unitAction (OppositePair.CommutesWith.units_inv (OppositePair.commutesWith_spectralEval ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact down ▸ X.laws.toBlockLaws.cancels_of_ge scaledPlane_fg complement_containsTail (plane_complement h.cd) (.inr (frameHyperplane_containsTail _ _))
      (.inl (scaledPlane_off h.ac h.ad))

theorem OffPlaneTest.over (h : FourDistinct a b c d) (hx : OffPlaneTest X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | AvoidsOrContains 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, down, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (frameHyperplane 1 c ⊓ frameHyperplane 1 d : BlockSubmodule p m) ≤ frameHyperplane 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .of_unitAction (.inv (.spectralEval ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact down ▸ .zeta (.inr ⟨frameHyperplane_containsTail _ _, mem_standardHyperplane.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem remove_planes (h : FourDistinct a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.UnitFiltration} (hx : ∀ D l, OffPlaneTest X a c d (x D l))
    (hy : ∀ D l, OffPlaneTest X a c d (y D l))
    (r : UniformStepError p (fun D l => x D l ⊞₂ X.assign (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.assign (scaledPlane 1 c d))
      fun D l => y D l ⊞₂ X.assign (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.assign (scaledPlane 1 c d)) : UniformStepError p x y := by
  let n := X.complementaryPair scaledPlane_fg complement_containsTail (plane_complement h.cd)
  have z : n.CancelsOnSteps (X.assign (scaledPlane (p ^ (m + 1 - i)) c d)) :=
    X.laws.toBlockLaws.cancels_of_le scaledPlane_fg complement_containsTail (plane_complement h.cd) (.inl scaledPlane_fg) (.inl scaledPlane_le_plane)
  obtain ⟨e, he⟩ := UniformStepError.remove_shift n.opposite (fun D l => n.opposite.cancels_box ((hx D l).cancels h) z)
    (fun D l => n.opposite.cancels_box ((hy D l).cancels h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine WeightedFrame.remove_levels_stepError 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact scaledPlane_levels (p := p) (m := m) c d i ▸ hD l

variable (X) in
include regular base in
theorem comparison_at_level (hi : i ≤ m) (h : a ≠ b) : X.SlopeComparison i a b := by
  obtain ⟨c, d, h⟩ := exists_four_distinct h
  exact remove_planes h hi (fun _ _ => sheared_slopeTest_off X h _) (fun _ _ => slopeTest_off X h _) (comparison_with_planes X regular base h hi)


end AxisLift
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
