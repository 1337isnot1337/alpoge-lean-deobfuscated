/- Reading edition
Represents indexed lists by finitely supported coefficient chains and establishes
approximation relations describing how chain addition, torus actions, and conjugated
transvections transform orbit points.
-/

module

public import P.CoordinateModels.T.TorusOrbitEnergyCocyclesPart2
public import P.CoordinateModels.W.WittLiftsAndAdditivityDefects
import P.CoordinateModels.G.GradingEquivariantAutomorphismsPart2
import P.CoordinateModels.C.CentredProjectionsAndTransvectionGradingsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

abbrev CoeffChains (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → PrimeFieldClosure p) →₀ LevelVector p m
def toFinsupp2 (𝔴 : IndexedLevelList p m ι) : CoeffChains p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def dyadicScale (x : CoeffChains p m ι) : IndexedLevelList p m ι := x.support.toList.map fun t => (x t, t)
def scaleChain (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : CoeffChains p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem toFinsupp_toList (x : CoeffChains p m ι) : toFinsupp2 (dyadicScale x) = x := by
  simp only [toFinsupp2, dyadicScale, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem toFinsupp_append (𝔴 levelList2 : IndexedLevelList p m ι) : toFinsupp2 (𝔴 ++ levelList2) = toFinsupp2 𝔴 + toFinsupp2 levelList2 := by simp [toFinsupp2]
theorem scaleChain_add (χ χ' : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : scaleChain (χ + χ') w = scaleChain χ w + scaleChain χ' w := by
  ext; simp [scaleChain, add_smul]
theorem scaleChain_neg (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : scaleChain (-χ) w = -scaleChain χ w := by
  ext; simp [scaleChain, neg_smul]
theorem scaleChain_zero (w : LevelVector p m) : scaleChain (0 : MulGroupRing (ι → PrimeFieldClosure p)) w = 0 := by simp [scaleChain]
theorem scaleChain_single (z : ℤ) (t : ι → PrimeFieldClosure p) (w : LevelVector p m) :
    scaleChain (z • monoElt t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [scaleChain, monoElt, Finsupp.single_apply, h]
theorem toFinsupp_cons (l : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (l :: 𝔴) = Finsupp.single l.2 l.1 + toFinsupp2 𝔴 := by simp [toFinsupp2]
theorem scaleChain_apply (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) (t : ι → PrimeFieldClosure p) :
    scaleChain χ w t = χ.coeff t • w := rfl
theorem scaleChain_mul_single (s : ι → PrimeFieldClosure p) (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) :
    scaleChain (monoElt s * χ) w = (scaleChain χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [scaleChain]
  | add f g hf hg => rw [mul_add, scaleChain_add, scaleChain_add, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [scaleChain, monoElt, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem fst_eq_of_mem_toList {x : CoeffChains p m ι} {l : LevelVector p m × (ι → PrimeFieldClosure p)} (h : l ∈ dyadicScale x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem scaleChain_add_apply_eq_zero {a b : ℕ} (hab : a ≠ b) (χ : MulGroupRing (ι → PrimeFieldClosure p)) {y : CoeffChains p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → PrimeFieldClosure p) : (scaleChain χ (basisVector b) + y : CoeffChains p m ι) t a = 0 := by
  simp [scaleChain_apply, hy, Finsupp.single_eq_of_ne hab]
private theorem toFinsupp_map_mul (s : ι → PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (𝔴.map fun l => (l.1, s * l.2)) = (toFinsupp2 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [toFinsupp2]
  | cons l 𝔴 ih =>
    rw [List.map_cons, toFinsupp_cons, toFinsupp_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def coordinateTransfer (a b : ℕ) : CoeffChains p m ι →+ CoeffChains p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVector b : LevelVector p m)).toAddMonoidHom
private theorem coordShift_apply (a b : ℕ) (x : CoeffChains p m ι) (t : ι → PrimeFieldClosure p) :
    coordinateTransfer a b x t = x t a • basisVector b := rfl
private theorem toFinsupp_flatMap (a b : ℕ) (s : ι → PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (𝔴.flatMap fun l => [l, (l.1 a • basisVector b, s * l.2)]) =
      toFinsupp2 𝔴 + (coordinateTransfer a b (toFinsupp2 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [toFinsupp2]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, toFinsupp_append, ih, toFinsupp_cons, toFinsupp_cons, toFinsupp_cons, map_add, Finsupp.mapDomain_add]
    simp [toFinsupp2, coordinateTransfer, Finsupp.mapDomain_single]
    abel

namespace TorusOrbits
private theorem stable_toList_erase (x : CoeffChains p m ι) (t : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (X.orbitPoint (dyadicScale x)) (X.orbitPoint ((x t, t) :: dyadicScale (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact UniformGeometricApprox.of_eq2 fun D i => by
      rw [word_point_cons, ht, torusConjugate_zero_vector, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : dyadicScale (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [dyadicScale, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.packed_stages_of_word_perm ?_
  rw [e, dyadicScale]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def chainAction (x : CoeffChains p m ι) : ℕ → ι → ValPreservingAut (Ω.Sub Unit) := X.orbitAt (dyadicScale x)
def projectiveNumerator (x : CoeffChains p m ι) : ℕ → ι → Ω.F := X.orbitPoint (dyadicScale x)
theorem stable_projectiveNumerator (𝔴 : IndexedLevelList p m ι) : UniformGeometricApprox p (X.orbitPoint 𝔴) (X.projectiveNumerator (toFinsupp2 𝔴)) := by
  induction 𝔴 with
  | nil => exact UniformGeometricApprox.of_eq2 fun D i => by simp [projectiveNumerator, toFinsupp2, dyadicScale]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [toFinsupp_cons]
    refine (UniformGeometricApprox.of_eq2 fun D i => X.word_point_cons _ _ D i).trans <|
      (ih.smul fun D i => X.indicatorWeight 0 w D (t i)).trans <|
      ((X.stable_toList_erase _ t).smul fun D i => X.indicatorWeight 0 w D (t i)).trans <|
      (UniformGeometricApprox.of_eq2 fun D i => ?_).trans (X.stable_toList_erase _ t).symm
    simp [word_point_cons, ← mul_smul, ← torusConjugate_add, Finsupp.erase_add]
theorem projectiveNumerator_zero (D : ℕ) (i : ι) : X.projectiveNumerator (0 : CoeffChains p m ι) D i = X.ζ (toFamily2 (basisVector 0)) := by
  simp [projectiveNumerator, dyadicScale, orbitPoint_nil]
theorem stable_action_add (𝔴 : IndexedLevelList p m ι) (x : CoeffChains p m ι) :
    UniformGeometricApprox p (fun D i => X.orbitAt 𝔴 D i • X.projectiveNumerator x D i) (X.projectiveNumerator (toFinsupp2 𝔴 + x)) := by
  have h := X.stable_projectiveNumerator (𝔴 ++ dyadicScale x)
  rw [toFinsupp_append, toFinsupp_toList] at h
  exact (UniformGeometricApprox.of_eq2 fun D i => (X.orbitPoint_append 𝔴 (dyadicScale x) D i).symm).trans h
theorem stable_chainAction_add (x y : CoeffChains p m ι) : UniformGeometricApprox p (fun D i => X.chainAction x D i • X.projectiveNumerator y D i) (X.projectiveNumerator (x + y)) := by
  have h := X.stable_action_add (dyadicScale x) y
  rw [toFinsupp_toList] at h
  exact h
theorem chainAction_smul_of_le_hyp (x : CoeffChains p m ι) (D : ℕ) (i : ι) {N : Condition p m} (h : isTame N) (hN : N ≤ hyp 1 0) :
    X.chainAction x D i • X.ζ N = X.ζ N := by
  simp only [chainAction, orbitAt, levelProduct]
  generalize (dyadicScale x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.torusConjugate_smul_of_le_hyp 0 _ D _ h hN]
theorem stable_projectiveNumerator_single (w : LevelVector p m) :
    UniformGeometricApprox p (X.projectiveNumerator (Finsupp.single (1 : ι → PrimeFieldClosure p) w)) fun _ _ => (X.affineLineGrading w).up := by
  have h := (X.stable_projectiveNumerator [(w, (1 : ι → PrimeFieldClosure p))]).symm
  rw [show toFinsupp2 [(w, (1 : ι → PrimeFieldClosure p))] = Finsupp.single 1 w by simp [toFinsupp2]] at h
  refine h.trans (UniformGeometricApprox.of_eq2 fun D i => ?_)
  simp [word_point_cons, orbitPoint_nil, indicatorWeight, act_shear_span]
theorem projectiveNumerator_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W, toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : CoeffChains p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.projectiveNumerator x D i) := by
  show X.Over 𝒩 (X.scale2 D ((dyadicScale x).at i))
  refine X.word_filtration_over hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [fst_eq_of_mem_toList hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : MulGroupRing (ι → PrimeFieldClosure p)) {y : CoeffChains p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem stable_torus_scale (r : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.coordGrading a).tor p D (r i)) • X.projectiveNumerator (scaleChain χ (basisVector a) + y) D i)
    (X.projectiveNumerator (scaleChain (monoElt (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVector a) + y)) := by
  have c₁ : ∀ D i, GradingEquivariant (X.leftComponent (Finsupp.single 0 1 + Finsupp.single a 1)) (X.chainAction (scaleChain χ (basisVector a)) D i) :=
    X.shear_product_grading_equivariant fun z hz l hl h => by
      rw [fst_eq_of_mem_toList hz, scaleChain_apply] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, GradingEquivariant (X.leftComponent (Finsupp.single a 1)) (X.chainAction y D i) :=
    X.shear_product_grading_equivariant fun z hz l hl h => by
      rw [fst_eq_of_mem_toList hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have hAtY : PrimeEventualFamily (X.coordGrading 0) p (X.projectiveNumerator y) := X.word_point_eventual_grading_bound _
  have hay : PrimeEventualFamily (X.leftComponent (Finsupp.single a 1)) p (X.projectiveNumerator y) :=
    (PrimeEventualFamily.of_cancels (y := fun _ _ => X.ζ (toFamily2 (basisVector 0))) fun _ _ =>
      X.gradingOf_cancels_zeta (admissible_line _) (homogeneous_basis_line _ 0)).smul_of_grading_equivariant c₂
  have h0q : PrimeEventualFamily (X.coordGrading 0) p fun D i => X.chainAction (scaleChain χ (basisVector a)) D i • X.projectiveNumerator y D i :=
    funext₂ (X.orbitPoint_append (dyadicScale (scaleChain χ (basisVector a))) (dyadicScale y)) ▸ X.word_point_eventual_grading_bound _
  have haq : PrimeEventualFamily (X.leftComponent (Finsupp.single a 1)) p fun D i => X.chainAction (scaleChain χ (basisVector a)) D i • X.projectiveNumerator y D i := by
    have := X.bounded_add ((X.bounded_add hAtY hay).smul_of_grading_equivariant c₁) (X.bounded_neg h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, unitAction2 ((X.leftComponent (Finsupp.single a 1)).tor p D (r i)) • X.projectiveNumerator y D i = X.projectiveNumerator y D i :=
    fun D i => by
      show _ • (X.chainAction y D i • X.ζ (toFamily2 (basisVector 0))) = X.chainAction y D i • X.ζ (toFamily2 (basisVector 0))
      rw [← mul_smul, ← (c₂ D i).commute_tor, mul_smul]
      exact congrArg (X.chainAction y D i • ·) (X.tor_fixes_basis_line _ 0 D _)
  refine ((X.stable_chainAction_add _ y).symm.smul fun D i => unitAction2 ((X.coordGrading a).tor p D (r i))).trans ?_
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans
    (((X.stable_torus_add h0q haq r).smul fun D i =>
      (unitAction2 ((X.leftComponent (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, coordGrading]
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans
    (((X.stable_torus_add hAtY hay r).smul fun D i =>
      (unitAction2 ((X.leftComponent (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.chainAction (scaleChain χ (basisVector a)) D i).trans ?_)
  · rw [← mul_smul (unitAction2 _) (X.chainAction _ D i), ← (c₁ D i).commute_tor]
    simp only [mul_smul]
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans ((X.stable_action_add ((dyadicScale (scaleChain χ (basisVector a))).map fun l =>
    (l.1, (fun i => (r i : PrimeFieldClosure p)) * l.2)) y).trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.tor_conjugate_shear_product, map_inv, mul_smul, mul_smul]
    rfl
  · rw [toFinsupp_map_mul, toFinsupp_toList, scaleChain_mul_single]
theorem stable_torusConjugate_shift (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (fun D i => X.indicatorWeight a (basisVector b) D (s i) • X.projectiveNumerator (scaleChain χ (basisVector a) + y) D i)
      (X.projectiveNumerator (scaleChain χ (basisVector a) + (scaleChain (monoElt s * χ) (basisVector b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (PrimeFieldClosure p)ˣ, ∀ i, s i ≠ 0 → (r i : PrimeFieldClosure p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : PrimeFieldClosure p) else 1) * (fun i => (r i : PrimeFieldClosure p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have hPairEval : coordinateTransfer a b (scaleChain (monoElt (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVector a) + y) =
      scaleChain (monoElt (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVector b) := by
    ext t : 1
    simp [coordShift_apply, scaleChain_apply, hy]
  let S := fun D i => unitAction2 ((X.coordGrading a).tor p D (r i))
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans <|
    ((X.stable_torus_scale ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (transvectionElem a (basisVector b))).trans <|
    (UniformGeometricApprox.of_eq2 fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.conditional_basis_shear_word_point ha hb hab s _ D i))).trans <|
    ((X.stable_projectiveNumerator _).smul fun D i => (S D i)⁻¹).trans <|
    (UniformGeometricApprox.of_eq2 fun D i => ?_).trans <|
    ((X.stable_torus_scale ha χ (scaleChain_add_apply_eq_zero hab (monoElt s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    UniformGeometricApprox.of_eq2 fun D i => inv_smul_smul _ _
  · unfold indicatorWeight
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [toFinsupp_flatMap, toFinsupp_toList, hPairEval, ← scaleChain_mul_single, ← mul_assoc, ← monoElt_mul, hs, add_comm (scaleChain _ (basisVector b)),
      add_assoc]
theorem stable_torusConjugate_inv_shift (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (fun D i => (X.indicatorWeight a (basisVector b) D (s i))⁻¹ • X.projectiveNumerator (scaleChain χ (basisVector a) + y) D i)
      (X.projectiveNumerator (scaleChain χ (basisVector a) + (scaleChain (-(monoElt s * χ)) (basisVector b) + y))) := by
  have h := X.stable_torusConjugate_shift ha χ (scaleChain_add_apply_eq_zero hab (-(monoElt s * χ)) hy) hb hab s
  refine ((h.trans (UniformGeometricApprox.of_eq2 fun D i => by rw [scaleChain_neg, add_neg_cancel_left])).smul fun D i =>
    (X.indicatorWeight a (basisVector b) D (s i))⁻¹).symm.trans (UniformGeometricApprox.of_eq2 fun D i => inv_smul_smul _ _)
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
