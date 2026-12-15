/- Reading edition
Establishes extensionality and graded membership for bounded Witt evaluations, then
combines invariant grading construction with coefficient family realization to produce a
compatible graded Witt representation lift.
-/

module

public import P.CoordinateModels.G.GradedTranslationSpaceExistence
public import P.CoordinateModels.S.ScaledEmbeddings
public import P.CoordinateModels.S.SetProjectionVectorAction

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem ext_of_combine_eq {x x' : BoundedWittIndex p j s → M.toSubmoduleModel.W}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), evaluate4 ξ x = evaluate4 ξ x') : x = x' :=
  sub_eq_zero.1 <| eq_zero_of_evalBounded_eq_zero fun ξ => by simpa [evaluate4, smul_sub, sub_eq_zero] using h ξ

theorem combine_apply_endo (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (f : M.toSubmoduleModel.endomorphismAlgebra)
    (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) :
    evaluate4 ξ (fun I => f.1 (x I)) = f.1 (evaluate4 ξ x) := by
  simp [evaluate4, map_sum]

theorem combine_mem2 {S : M.Sub Unit} {x : BoundedWittIndex p j s → M.toSubmoduleModel.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (fun _ : Unit => evaluate4 ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [evaluate4]

theorem mem_graded_of_combine_mem {ι : Type} (G : respectsWeights M ι) {H : Set ι} {x : BoundedWittIndex p j s → M.toSubmoduleModel.W}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), (fun _ : Unit => evaluate4 ξ x) ∈ (G.sub2 H).1)
    (I : BoundedWittIndex p j s) :
    (fun _ : Unit => x I) ∈ (G.sub2 H).1 := by
  rw [mem_sub_iff G]
  exact congrFun (ext_of_combine_eq (x := fun I => (G.prob H).1 (x I)) fun ξ => by
    rw [combine_apply_endo, (mem_sub_iff G).1 (h ξ)]) I
end Values

section Degree
variable (w : IntervalDimensionModel M j c) {s : B → ℕ}

def shiftedDegree (I : BoundedWittIndex p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - WittPolynomials.slotDegree p I.1 β

theorem degree_matrix_apply_fiber (d : B → ℕ) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) (I : BoundedWittIndex p j s) :
    endMatrixAction (w.degree4 s d) x I = (w.G.prob {h | shiftedDegree I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.slotDegree p I.1 β} =
      {h | shiftedDegree I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, shiftedDegree]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [endMatrixAction_apply, Finset.sum_eq_single I
    (fun I' _ hI => by simp [IntervalDimensionModel.degree4, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    IntervalDimensionModel.degree4, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem shifted_degree_bounds (I : BoundedWittIndex p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ shiftedDegree I h β ∧ shiftedDegree I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [shiftedDegree] <;> omega

variable {A : M.Sub (BoundedWittIndex p j s)} {r : ℝ} (Z : ScaledEmbedding A r)

theorem exists_grading_of_invariant (hA : ∀ d, A.mapEndMatrix (w.degree4 s d) ≤ A) :
    ∃ G : respectsWeights Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = endMatrixAction (w.degree4 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (shiftedDegree (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have hImageMem I h (hh : h ∈ w.G.π.support) : shiftedDegree I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have hRepEq d y I : Z.rep ((g d).1 y) I = (w.G.prob {h | shiftedDegree I h = d}).1 (Z.rep y I) := by
    rw [hg, degree_matrix_apply_fiber]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.prob ({h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [hRepEq, hRepEq, set_proj_apply_set_proj]
  have off d (hd : d ∉ D) : g d = 0 := Z.endo_ext_of_rep fun y => funext fun I => by
    rw [hRepEq, set_proj_eq_zero_of_disjoint (s := {h | shiftedDegree I h = d}) _ fun h hh e => hd (e ▸ hImageMem I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, trace_zero_on_real_span := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.endo_ext_of_rep fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, hRepEq]
  · refine Z.endo_ext_of_rep fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), set_proj_empty]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.endo_ext_of_rep fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (sum_fiber_set_proj_eq_one w.G _ (hImageMem I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      hRepEq] at e ⊢
    simp [e]
end Degree

variable {w : IntervalDimensionModel M j c} {s : B → ℕ} (C : GradedTranslationSpace w s) {r : ℝ} (Z : ScaledEmbedding C.𝕄 r)

structure IsCompatibleLift (a : GradedWittRepresentation Z.N j) : Prop where
  intervalGrading : ∀ d y, Z.rep ((a.G.π d).1 y) = endMatrixAction (w.degree4 _ d) (Z.rep y)
  val : ∀ (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) y,
    evaluate4 ξ (Z.rep ((evaluate2 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate4 (ξ + ε) (Z.rep y))

theorem exists_coeff_family_realizing : ∃ T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ Z.N.toSubmoduleModel.endomorphismAlgebra,
    (∀ J y, Z.rep ((T J).1 y) = endMatrixAction (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) y,
      evaluate4 ξ (Z.rep ((evaluate2 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluate4 (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.diagonal_equalizer_stable J)
  have hT J (hIndexJ : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    hIndexJ (Z.endo_ext_of_rep fun y => by rw [ht, h0]; funext I; simp [endMatrixAction_apply])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, evaluate2, WittPolynomials.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem exists_compatible_lift : ∃ a : GradedWittRepresentation Z.N j, IsCompatibleLift C Z a := by
  obtain ⟨G, hG⟩ := exists_grading_of_invariant w Z C.blockOfSubmodules
  obtain ⟨T, hTSub, hTProp⟩ := exists_coeff_family_realizing C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, hTProp⟩⟩
  · exact Z.endo_ext_of_rep fun y => by rw [hTSub, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.endo_ext_of_rep fun y => ext_of_combine_eq fun ξ => ?_
    change evaluate4 ξ (Z.rep ((evaluate2 T (ε + ε')).1 y)) = evaluate4 ξ (Z.rep ((evaluate2 T ε).1 ((evaluate2 T ε').1 y)))
    rw [hTProp, hTProp, hTProp, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.endo_ext_of_rep fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [hTSub, hG]
    exact C.hom _ (Z.rep_mem y) I d

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
