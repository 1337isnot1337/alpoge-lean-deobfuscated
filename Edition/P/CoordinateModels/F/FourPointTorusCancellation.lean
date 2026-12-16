/- Reading edition
Proves X.ComplementaryUnitApprox i a b for i ≤ m and a ≠ b by lifting level 0 via
torus-equivariant paired shears on four coordinates and cancelling auxiliary blocks.
-/

module

public import P.CoordinateModels.C.ComplementaryUnitShearApproximation
public import P.CoordinateModels.P.PairedShearsAndSlopeSubmodules
import P.CoordinateModels.M.ModularEmbeddingConsequences

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : Condition p m} {s q : ZMod (p ^ (m + 1))}

theorem tor_smul_eq_of_cancels {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : unitAction2 (n.tor p D t) • y = y :=
  smul_eq_self_of_stab fun a => GradingRep.stab_calc (h a) _

theorem inv_tor_smul_eq_of_cancels {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : unitAction2 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, tor_smul_eq_of_cancels h]

theorem smul_inv_tor_eq_actGrading (g : LinearGroup p m) (n : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • unitAction2 (n.tor p D t)⁻¹ • y = unitAction2 ((X.actGrading g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.action_mul_torus, mul_smul]

theorem smul_inv_tor_of_preserves_grading {g : LinearGroup p m} (h : mapsLevels g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • unitAction2 ((X.gradingOf k).tor p D t)⁻¹ • y = unitAction2 ((X.gradingOf k).tor p D t)⁻¹ • X.a g • y := by
  rw [smul_inv_tor_eq_actGrading, X.actGrading_gradingOf h]

theorem preserves_grading_mul {g g' : LinearGroup p m} (h : mapsLevels g k k) (h' : mapsLevels g' k k) : mapsLevels (g * g') k k := fun w => by
  rw [actOn_mul, h' w, h w]

abbrev pairGradingWeight (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem paired_shear_preserves_pair_grading (h : FourPointHypotheses a b c d) : mapsLevels (pairedShear q a b c d) (pairGradingWeight a c) (pairGradingWeight a c) :=
  preserves_grading_mul (shear_preserves_grading (by simp [h.ac, h.ac.symm]) q)
    (shear_preserves_grading (by simp [h.a_ne_b.symm, h.b_ne_c, h.ad.symm, h.cd.symm]) q)

theorem graded_of_isUnit (h : a ≠ b) (hs : IsUnit s) : X.levelCompatible (Finsupp.single a 1) (twistedBlock i a b s) := by
  obtain ⟨c, d, h⟩ := exists_four_distinct h
  have f₀ : X.levelCompatible (pairGradingWeight a c) (twistedBlock 0 c d s) := .add
    (.of_homogeneous (.inl (twistedBlock_fg _ _ _ _)) (homogeneous_single_of_le_hyp (twistedBlock_le_hyp h.ac h.ad))) (X.level_zero_unit_block_compatible h.cd hs)
  have f₁ := f₀.map (paired_shear_preserves_pair_grading (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (twistedBlock_fg _ _ _ _))
  have fg := (act_fg_iff (g := pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (twistedBlock_fg 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((pairGradingWeight a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [erase_pair_pairedShear_twistedBlock h, e] at f₂

def pairGradingTwist (a c : ℕ) (N : Condition p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F := unitAction2 ((X.gradingOf (pairGradingWeight a c)).tor p D t)⁻¹ • X.ζ N

theorem packed_pair_twist_single_twist (h : FourPointHypotheses a b c d) (hs : IsUnit s) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D x => pairGradingTwist X a c (twistedBlock i a b s) D (t x)) fun D x => X.inverseTorusTranslate i a b s D (t x) := by
  have k : (X.gradingOf (Finsupp.single c 1)).CancelsOnSteps (X.ζ (twistedBlock i a b s)) :=
    X.gradingOf_cancels_zeta (.inl (twistedBlock_fg _ _ _ _)) (homogeneous_single_of_le_hyp (twistedBlock_le_hyp h.ac.symm h.b_ne_c.symm))
  have := EquivariantGaussianEmbedding.stable_torus_add ((graded_of_isUnit X (i := i) h.a_ne_b hs).toPrimeEventualFamily ι) (PrimeEventualFamily.of_cancels fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, tor_smul_eq_of_cancels k] at this
  simp only [map_inv (GradingRep.tor _ _ _)] at this
  exact this

theorem paired_shear_smul_eq_single (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) :
    X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • X.inverseTorusTranslate i a b s D t = X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b s D t := by
  have g : mapsLevels (transvectionElem c (basisVector d : LevelVector p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using shear_preserves_grading (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, EquivariantGaussianEmbedding.inverseTorusTranslate, EquivariantGaussianEmbedding.coordGrading, smul_inv_tor_of_preserves_grading X g, X.action_smul_zeta _ (.inl (twistedBlock_fg _ _ _ _)),
    shear_fix_of_le_hyp _ (twistedBlock_le_hyp h.ac.symm h.b_ne_c.symm)]

abbrev ComplementaryUnitPair (p : ℕ) [Fact p.Prime] : Type := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1}

theorem packed_paired_shear_twists (h : FourPointHypotheses a b c d) : UniformGeometricApprox p (ι := ComplementaryUnitPair p)
    (fun D x => X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • pairGradingTwist X a c (modularAction (pairedShear q a b c d) (twistedBlock 0 c d (-1))) D x.1.1)
    fun D x => pairGradingTwist X a c (modularAction (pairedShear q a b c d) (twistedBlock 0 c d 1)) D x.1.2 := by
  have comm : transvectionElem a (basisVector b) * transvectionElem c (basisVector d) = transvectionElem c (basisVector d) * transvectionElem a (basisVector b : LevelVector p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mul_apply2, transvectionElem_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.b_ne_c.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : UniformGeometricApprox p (ι := ComplementaryUnitPair p)
      (fun D x => X.a (transvectionElem c (basisVector d) * transvectionElem a (basisVector b)) • pairGradingTwist X c a (twistedBlock 0 c d (-1)) D x.1.1)
      fun D x => pairGradingTwist X c a (twistedBlock 0 c d 1) D x.1.2 := by
    refine ((packed_pair_twist_single_twist X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [paired_shear_smul_eq_single X h.symm]
    exact (X.complementaryUnitApprox_zero h.cd).trans (packed_pair_twist_single_twist X h.symm isUnit_one _).symm
  have move : ∀ s D t, pairGradingTwist X a c (modularAction (pairedShear q a b c d) (twistedBlock 0 c d s)) D t =
      X.a (pairedShear q a b c d) • pairGradingTwist X c a (twistedBlock 0 c d s) D t := fun s D t => by
    rw [pairGradingTwist, pairGradingTwist, show pairGradingWeight c a = pairGradingWeight a c from add_comm _ _, smul_inv_tor_of_preserves_grading X (paired_shear_preserves_pair_grading h),
      X.action_smul_zeta _ (.inl (twistedBlock_fg _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, simultaneous_shears_commute h]
  simp only [map_mul X.a (pairedShear q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (pairedShear q a b c d)

theorem pair_twist_eq_with_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) (t : (PrimeFieldClosure p)ˣ) :
    pairGradingTwist X a c (modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s)) D t ⊞₂ X.ζ (scaledPlane 1 c d) =
      pairGradingTwist X a c (twistedBlock i a b s) D t ⊞₂ X.ζ (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (scaledPlane 1 c d) := by
  have fix : ∀ q, unitAction2 ((X.gradingOf (pairGradingWeight a c)).tor p D t)⁻¹ • X.ζ (scaledPlane q c d) = X.ζ (scaledPlane q c d) := fun q =>
    inv_tor_smul_eq_of_cancels (X.gradingOf_cancels_zeta (.inl scaledPlane_fg) (homogeneous_scaledPlane _)) D t
  have hDisj : Disjoint (twistedBlock i a b s) (scaledPlane ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (isCompl_plane_inf_hyp h.cd).disjoint.symm.mono
      (le_inf (twistedBlock_le_hyp h.ac.symm h.b_ne_c.symm) (twistedBlock_le_hyp h.ad.symm h.b_ne_d.symm)) scaledPlane_le_plane
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), pairGradingTwist, pairGradingTwist, ← ValPreservingAut.smul_box, ← ValPreservingAut.smul_box, ← ValPreservingAut.smul_box,
    ← X.zeta_sup_disjoint (.inl (twistedBlock_fg _ _ _ _)) (.inl scaledPlane_fg) hDisj,
    X.isGaussianEmbedding.mod _ _ (.inl (act_fg_iff.2 (twistedBlock_fg _ _ _ _))) (.inl scaledPlane_fg),
    X.isGaussianEmbedding.mod (_ ⊔ _) _ (.inl ((twistedBlock_fg _ _ _ _).sup scaledPlane_fg)) (.inl scaledPlane_fg), pairedShear_twistedBlock_sup_plane h, pairedShear_twistedBlock_inf_plane h hi, twistedBlock_sup_scaledPlane_inf_plane h,
    sup_assoc, sup_eq_right.2 scaledPlane_le_plane]

theorem paired_shear_fixes_auxiliary_block (h : FourPointHypotheses a b c d) : X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) • X.ζ (scaledPlane q c d) = X.ζ (scaledPlane q c d) := by
  rw [X.action_smul_zeta _ (.inl scaledPlane_fg), actOn_mul, shear_fix_scaledPlane h.cd, shear_fix_of_le_hyp _ (scaledPlane_le_hyp h.ac h.ad)]

theorem packed_shear_with_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) : UniformGeometricApprox p (ι := ComplementaryUnitPair p)
    (fun D x => X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b (-1) D x.1.1 ⊞₂ X.ζ (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (scaledPlane 1 c d))
    fun D x => X.inverseTorusTranslate i a b 1 D x.1.2 ⊞₂ X.ζ (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (scaledPlane 1 c d) := by
  have r := (packed_paired_shear_twists X (q := p ^ i) h).box (UniformGeometricApprox.refl2 fun _ _ => X.ζ (scaledPlane 1 c d))
  conv at r => enter [2, D, x]; rw [← paired_shear_fixes_auxiliary_block X h, ← ValPreservingAut.smul_box]
  simp only [pair_twist_eq_with_auxiliary_blocks X h hi, ValPreservingAut.smul_box, paired_shear_fixes_auxiliary_block X h] at r
  have l := (packed_pair_twist_single_twist X (i := i) h isUnit_one.neg fun x : ComplementaryUnitPair p => x.1.1).smul
    fun _ _ => X.a (transvectionElem a (basisVector b) * transvectionElem c (basisVector d))
  simp only [paired_shear_smul_eq_single X h] at l
  exact ((l.symm.box (.refl2 _)).box (.refl2 _)).trans
    (r.trans (((packed_pair_twist_single_twist X h isUnit_one _).box (.refl2 _)).box (.refl2 _)))

def IsAuxiliaryTwist (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : Condition p m) (n : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.down2 = X.ζ (hyp 1 a) ∧
    x = unitAction2 (n.tor p D t)⁻¹ • X.ζ B

theorem single_twist_is_auxiliary (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) : IsAuxiliaryTwist X a c d (X.inverseTorusTranslate i a b s D t) :=
  ⟨_, _, X.coordGrading a, D, t, ⟨span_singleton_fg _, le_inf (span_singleton_le_hyp (by simp [h.ac.symm])) (span_singleton_le_hyp (by simp [h.ad.symm]))⟩,
    ⟨twistedBlock_fg _ _ _ _, le_inf (twistedBlock_le_hyp h.ac.symm h.b_ne_c.symm) (twistedBlock_le_hyp h.ad.symm h.b_ne_d.symm)⟩,
    X.coordGrading_up a, X.coordGrading_down a, rfl⟩

theorem sheared_twist_is_auxiliary (h : FourPointHypotheses a b c d) (t : (PrimeFieldClosure p)ˣ) : IsAuxiliaryTwist X a c d (X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b s D t) := by
  refine ⟨modularAction (transvectionElem a (basisVector b)) (spanSingleton (basisVector a)), twistedBlock i a b (s + 1), X.actGrading (transvectionElem a (basisVector b)) (X.coordGrading a), D, t,
    ⟨act_fg_iff.2 (span_singleton_fg _), ?_⟩,
    ⟨twistedBlock_fg _ _ _ _, le_inf (twistedBlock_le_hyp h.ac.symm h.b_ne_c.symm) (twistedBlock_le_hyp h.ad.symm h.b_ne_d.symm)⟩, ?_, ?_, ?_⟩
  · rw [modularAction_span_singleton, transvectionElem_apply]
    exact le_inf (span_singleton_le_hyp (by simp [h.ac.symm, h.b_ne_c.symm]))
      (span_singleton_le_hyp (by simp [h.ad.symm, h.b_ne_d.symm]))
  · rw [← X.action_smul_zeta _ (.inl (span_singleton_fg _)), ← X.coordGrading_up]; rfl
  · rw [← shear_fix_of_le_hyp (basisVector b) (le_refl (hyp 1 a)), ← X.action_smul_zeta _ (.inr (cofinite_hyp _ _)), ← X.coordGrading_down]; rfl
  · rw [EquivariantGaussianEmbedding.inverseTorusTranslate, smul_inv_tor_eq_actGrading, X.action_smul_zeta _ (.inl (twistedBlock_fg _ _ _ _)), ← shear_twistedBlock h.a_ne_b, one_smul]

variable {X} {x : Ω.F}

theorem hyp_inf_hyp_admissible : isCofinite (hyp 1 c ⊓ hyp 1 d : Condition p m) := (cofinite_hyp _ _).inf2 (cofinite_hyp _ _)

theorem IsAuxiliaryTwist.cancelsOnSteps (h : FourPointHypotheses a b c d) (hx : IsAuxiliaryTwist X a c d x) :
    (X.gradingOfIsCompl scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)).CancelsOnSteps x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, down2, rfl⟩ := hx
  have le := fun {N} => X.isGaussianEmbedding.toIsModularEmbedding.cancels_of_le_either (N := N) scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)
  refine GradingRep.commutesWithCalc.cancelsOnSteps_smul (GradingRep.commutesWithCalc.inv2 (GradingRep.commutesWithCalc_of_cancels ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact down2 ▸ X.isGaussianEmbedding.toIsModularEmbedding.cancels_of_ge_either scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd) (.inr (cofinite_hyp _ _))
      (.inl (scaledPlane_le_hyp h.ac h.ad))

theorem IsAuxiliaryTwist.over (h : FourPointHypotheses a b c d) (hx : IsAuxiliaryTwist X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | compatibleAt 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, down2, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : Condition p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .unit_smul (.inv2 (.of_evalCalc ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact down2 ▸ .zeta (.inr ⟨cofinite_hyp _ _, mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem packed_cancel_auxiliary_blocks (h : FourPointHypotheses a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, IsAuxiliaryTwist X a c d (x D l))
    (hy : ∀ D l, IsAuxiliaryTwist X a c d (y D l))
    (r : UniformGeometricApprox p (fun D l => x D l ⊞₂ X.ζ (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (scaledPlane 1 c d))
      fun D l => y D l ⊞₂ X.ζ (scaledPlane (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (scaledPlane 1 c d)) : UniformGeometricApprox p x y := by
  let n := X.gradingOfIsCompl scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd)
  have z : n.CancelsOnSteps (X.ζ (scaledPlane (p ^ (m + 1 - i)) c d)) :=
    X.isGaussianEmbedding.toIsModularEmbedding.cancels_of_le_either scaledPlane_fg hyp_inf_hyp_admissible (isCompl_plane_inf_hyp h.cd) (.inl scaledPlane_fg) (.inl scaledPlane_le_plane)
  obtain ⟨e, he⟩ := UniformGeometricApprox.cancel_box_right n.up_down_opposite (fun D l => n.up_down_opposite.compatible_box ((hx D l).cancelsOnSteps h) z)
    (fun D l => n.up_down_opposite.compatible_box ((hy D l).cancelsOnSteps h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine EquivariantGaussianEmbedding.controlled_approx_cancel_finset_lines 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact scaledPlane_eq_iSup_linePoint (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem complementary_unit_approx (hi : i ≤ m) (h : a ≠ b) : X.ComplementaryUnitApprox i a b := by
  obtain ⟨c, d, h⟩ := exists_four_distinct h
  exact packed_cancel_auxiliary_blocks h hi (fun _ _ => sheared_twist_is_auxiliary X h _) (fun _ _ => single_twist_is_auxiliary X h _) (packed_shear_with_auxiliary_blocks X h hi)

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
