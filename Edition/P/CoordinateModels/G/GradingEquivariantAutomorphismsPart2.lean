/- Reading edition
Defines automorphisms commuting with the functional calculus of a grading, proves closure
under products and unit actions, and derives conjugation formulas for transvection and
torus elements acting on orbit points.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointProductsPart2
public import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSetsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates

section commutesWithCalc
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def GradingEquivariant (N : GradingRep M) (e : ValPreservingAut (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.mapEnd (N.subst_computed_inputs f)) = (e.1 S).mapEnd (N.subst_computed_inputs f)

namespace GradingEquivariant
variable {N : GradingRep M} {e e' : ValPreservingAut (M.Sub Unit)}
theorem one2 : GradingEquivariant N 1 :=
  fun _ _ => rfl
theorem mul (h : GradingEquivariant N e) (h' : GradingEquivariant N e') : GradingEquivariant N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem abelianProd {l : List (ValPreservingAut (M.Sub Unit))} (h : ∀ e ∈ l, GradingEquivariant N e) : GradingEquivariant N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one2 h
theorem scaleParameter {u : (Compatibility M)ˣ} (h : N.commutesWithCalc u.1) : GradingEquivariant N (unitAction2 u) :=
  fun f S => by
    change (S.mapEnd _).mapEnd u.1 = (S.mapEnd u.1).mapEnd _
    rw [← SubmoduleModel.Sub.mapEnd_mul, ← SubmoduleModel.Sub.mapEnd_mul, (h f).eq]
theorem stackedShiftMatrix (h : GradingEquivariant N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : IsEigen (N.subst_computed_inputs f) x y c) :
    IsEigen (N.subst_computed_inputs f) (e • x) (e • y) c :=
  fun a => by
    rw [ValPreservingAut.smul_step_of_ne_zero, ValPreservingAut.smul_step_of_ne_zero, ← h]
    exact e.1.monotone (s a)
theorem commute_tor (h : GradingEquivariant N e) (p D : ℕ) (t : Kˣ) :
    e * unitAction2 (N.tor p D t) = unitAction2 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end GradingEquivariant

theorem PrimeEventualFamily.smul_of_grading_equivariant {N : GradingRep M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : PrimeEventualFamily N p y)
    {e : ℕ → ι → ValPreservingAut (M.Sub Unit)}
    (he : ∀ D i, GradingEquivariant N (e D i)) : PrimeEventualFamily N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).stackedShiftMatrix (hD i f hf hp)
end commutesWithCalc

section PointDifferenceCriterion
variable {p m : ℕ}
theorem shear_preserves_weight_of_support {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    mapsLevels (transvectionElem a u) k k :=
  shear_preserves_grading (mem_grade_iff.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem shear_mul_zero_shear {a : ℕ} (ha : a ≠ 0) {w : LevelVector p m} (hw : w 0 = 0) (u : LevelVector p m) :
    transvectionElem a w * transvectionElem 0 u = transvectionElem 0 (u + u a • w.erase a) * transvectionElem a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((transvectionElem a w).1 ((transvectionElem 0 u).1 v)) l = ((transvectionElem 0 _).1 ((transvectionElem a w).1 v)) l
    simp only [transvectionElem_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem admissible_line (v : LevelVector p m) : isTame (toFamily2 v) :=
  .inl (Submodule.fg_span_singleton _)
theorem homogeneous_basis_line (k : ℕ →₀ ℤ) (a : ℕ) : PositivelyHomogeneous k (toFamily2 (basisVector a : LevelVector p m)) :=
  homogeneous_of_le_grade ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_grade_iff.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end PointDifferenceCriterion

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
theorem grading_equivariant_of_fixed {g : LinearGroup p m} {N : GradingRep Ω} (h : X.actGrading g N = N) : GradingEquivariant N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.mapEnd _) = ((X.act.hom g).app Unit S).mapEnd _
    rw [app_endoMap, N.map_calc (X.act.hom_preserves_rank g), show N.map (X.act.hom_preserves_rank g) = N from h]
theorem weighted_shear_grading_equivariant {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : PrimeFieldClosure p) :
    GradingEquivariant (X.leftComponent k) (X.indicatorWeight a u D t) := by
  unfold indicatorWeight
  split
  · exact GradingEquivariant.one2
  · exact ((GradingEquivariant.scaleParameter (X.gradingOf_compatible k _ _).inv2).mul (X.grading_equivariant_of_fixed (X.limitSmul_gradingOf (shear_preserves_weight_of_support h)))).mul
      (GradingEquivariant.scaleParameter (X.gradingOf_compatible k _ _))
theorem shear_product_grading_equivariant {k : ℕ →₀ ℤ} {𝔴 : IndexedLevelList p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    GradingEquivariant (X.leftComponent k) (X.orbitAt 𝔴 D i) := by
  unfold orbitAt levelProduct IndexedLevelList.at
  refine GradingEquivariant.abelianProd fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.weighted_shear_grading_equivariant (h x hx) D _
theorem tor_fixes_basis_line (k : ℕ →₀ ℤ) (a D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 ((X.leftComponent k).tor p D t) • X.ζ (toFamily2 (basisVector a)) = X.ζ (toFamily2 (basisVector a)) :=
  smul_eq_self_of_stab fun c => GradingRep.stab_diagonal (X.gradingOf_cancels_zeta (admissible_line _) (homogeneous_basis_line k a) c) _

theorem shear_product_cons (x : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitAt (x :: 𝔴) D i = X.indicatorWeight 0 x.1 D (x.2 i) * X.orbitAt 𝔴 D i := by simp [orbitAt, levelProduct, IndexedLevelList.at]
theorem word_point_eq_shear_product_smul (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) : X.orbitPoint 𝔴 D i = X.orbitAt 𝔴 D i • X.ζ (toFamily2 (basisVector 0)) := rfl
theorem word_point_cons (x : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitPoint (x :: 𝔴) D i = X.indicatorWeight 0 x.1 D (x.2 i) • X.orbitPoint 𝔴 D i :=
  (by rw [word_point_eq_shear_product_smul, word_point_eq_shear_product_smul, shear_product_cons, mul_smul])
theorem tor_conjugate_shear_product (𝔴 : IndexedLevelList p m ι) (r : ι → (PrimeFieldClosure p)ˣ) (D : ℕ) (i : ι) :
    unitAction2 ((X.coordGrading 0).tor p D (r i))⁻¹ * X.orbitAt 𝔴 D i * unitAction2 ((X.coordGrading 0).tor p D (r i)) =
      X.orbitAt (𝔴.map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [orbitAt, levelProduct, IndexedLevelList.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, shear_product_cons, Pi.mul_apply]
    rw [← ih, ← torusConjugate_conj_mul]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem basis_shear_mul_weighted_shear {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (transvectionElem a (basisVector b)) * X.indicatorWeight 0 u D t = X.indicatorWeight 0 (u + u a • basisVector b) D t * X.a (transvectionElem a (basisVector b)) := by
  have hS : GradingEquivariant (X.coordGrading 0) (X.a (transvectionElem a (basisVector b))) := X.grading_equivariant_of_fixed (X.limitSmul_gradingOf (shear_preserves_weight_of_support fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [torusConjugate_zero, torusConjugate_zero, mul_one, one_mul]
  have h1 := hS.commute_tor p D t⁻¹
  rw [map_inv] at h1
  have hTransvectionProduct : X.a (transvectionElem a (basisVector b)) * X.a (transvectionElem 0 u) =
      X.a (transvectionElem 0 (u + u a • basisVector b)) * X.a (transvectionElem a (basisVector b)) := by
    rw [← map_mul, ← map_mul, shear_mul_zero_shear ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [indicatorWeight, indicatorWeight, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (transvectionElem a (basisVector b))) (X.a (transvectionElem 0 u)), hTransvectionProduct]
  simp only [mul_assoc, hS.commute_tor p D t]
open Classical in
theorem conditional_basis_shear_word_point {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (transvectionElem a (basisVector b))) • X.orbitPoint 𝔴 D i =
      X.orbitPoint (𝔴.flatMap fun x => [x, (x.1 a • basisVector b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, orbitPoint_nil]
    split_ifs
    · exact one_smul _ _
    · rw [X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, shear_basis_of_ne _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, word_point_cons, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, torusConjugate_zero, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.basis_shear_mul_weighted_shear ha hb hab, X.torusConjugate_add, mul_smul, mul_smul]
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
