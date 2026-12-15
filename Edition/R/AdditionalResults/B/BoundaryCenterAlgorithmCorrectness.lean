/- Reading edition
Combines facts about iterated boundary center blowups to prove the algorithm stabilises
with nonempty centers inside the boundary, preserves monomiality, and satisfies a bundled
specification of center properties.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryCenterSelection
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BoundaryCenterIterationAndStabilization
import R.AdditionalResults.M.MonomialBoundaryBlowupDescent
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def finalProblem (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : ResolutionProblem.{u} :=
  @ResolutionProblem.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem final_problem_base (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).base = T.base := rfl

@[simp]
theorem final_problem_scheme (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).scheme = s.obj s.length := rfl

@[simp]
theorem final_problem_structure_map (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).structureMap2 = s.proj s.length ≫ T.structureMap2 := rfl

@[simp]
theorem final_problem_ideal (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).ideal = s.ideal s.length := rfl

@[simp]
theorem final_problem_mult (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).mult = T.mult := rfl

@[simp]
theorem final_problem_boundary (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (finalProblem T s).boundary = s.boundary s.length := rfl

noncomputable abbrev iteratedSequence (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) (n : ℕ) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
    (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) n

noncomputable abbrev stableLength (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) : ℕ :=
  boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary

theorem min_boundary_card_ne_zero_of_admissible (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible s) :
    minBoundaryCardinality (finalProblem T s).ideal (finalProblem T s).mult
      (finalProblem T s).boundary ≠ 0 := by
  intro h0
  have hc : selectedBoundaryCenter (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    selected_center_eq_top_of_min_zero (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem admissible_of_min_boundary_card_ne_zero (hBasic : BoundaryIntersectionHypotheses.{u})
    (T : ResolutionProblem.{u}) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hs : MonomialInvariant.IsMonomialOnOrderLocus (finalProblem T s))
    (h : minBoundaryCardinality (finalProblem T s).ideal (finalProblem T s).mult
      (finalProblem T s).boundary ≠ 0) :
    MarkedBlowupSequenceData.BoundaryCenterAdmissible s :=
  selected_boundary_center_admissible hBasic hs h

private theorem final_problem_eq_of_length (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    finalProblem T s =
      @ResolutionProblem.mk T.base T.instField (s.obj n) (s.proj n ≫ T.structureMap2) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem problem_mk_eq_of_scheme_eq {k : Type u} [instField9 : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @ResolutionProblem.mk k instField9 A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @ResolutionProblem.mk k instField9 B q J m E := by
  subst hAB
  refine ResolutionProblem.mk_congr2 _ _ ?_ ?_ ?_ <;> simp

private theorem step_eq_self_of_not_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : ¬ MarkedBlowupSequenceData.BoundaryCenterAdmissible s) :
    MarkedBlowupSequenceData.boundaryCenterStep hinv s = s := by
  unfold MarkedBlowupSequenceData.boundaryCenterStep
  rw [dif_neg h]

private theorem monomial_final_problem_step
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hs : MonomialInvariant.IsMonomialOnOrderLocus (finalProblem T s)) :
    MonomialInvariant.IsMonomialOnOrderLocus
      (finalProblem T (MarkedBlowupSequenceData.boundaryCenterStep hinv s)) := by
  by_cases hMarked : MarkedBlowupSequenceData.BoundaryCenterAdmissible s
  · have hlen := MarkedBlowupSequenceData.boundary_center_step_length_of_adm hinv s hMarked
    have hobj := MarkedBlowupSequenceData.boundary_center_step_obj_succ hinv s hMarked
    have hIdealStep := MarkedBlowupSequenceData.boundary_center_step_ideal_succ hinv s hMarked
    have hBoundaryStep2 := MarkedBlowupSequenceData.boundary_center_step_boundary_succ hinv s hMarked
    have hProjStep2 := MarkedBlowupSequenceData.boundary_center_step_proj_succ hinv s hMarked
    have hBoundaryCard := min_boundary_card_ne_zero_of_admissible T s hMarked
    have key : finalProblem T (MarkedBlowupSequenceData.boundaryCenterStep hinv s) =
        selectedBoundaryBlowup (finalProblem T s) := by
      rw [final_problem_eq_of_length T (MarkedBlowupSequenceData.boundaryCenterStep hinv s) (s.length + 1)
          hlen, hProjStep2, hIdealStep, hBoundaryStep2]
      simp only [Category.assoc]
      exact problem_mk_eq_of_scheme_eq hobj _ _ _ _
    rw [key]
    exact selected_blowup_is_monomial hBasic hs hBoundaryCard
  · rw [step_eq_self_of_not_admissible hinv s hMarked]
    exact hs

theorem monomial_final_problem_iterate
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (n : ℕ) :
    MonomialInvariant.IsMonomialOnOrderLocus (finalProblem T (iteratedSequence hinv T n)) := by
  induction n with
  | zero =>
    have h0 : iteratedSequence hinv T 0 =
        trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary :=
      MarkedBlowupSequenceData.iterate_boundary_center_step_zero hinv _
    rw [h0]
    have hFinalEq : finalProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) = T := by
      rw [final_problem_eq_of_length T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) 0
        (trivialMarkedData_length T.structureMap2 T.ideal T.mult T.boundary)]
      exact ResolutionProblem.mk_congr2 T.scheme T.mult (Category.id_comp T.structureMap2)
        (trivialMarkedData_ideal T.structureMap2 T.ideal T.mult T.boundary 0)
        (trivialMarkedData_boundary T.structureMap2 T.ideal T.mult T.boundary 0)
    rw [hFinalEq]
    exact hT
  | succ n ih =>
    have hMarked : iteratedSequence hinv T (n + 1) =
        MarkedBlowupSequenceData.boundaryCenterStep hinv (iteratedSequence hinv T n) :=
      MarkedBlowupSequenceData.iterate_boundary_center_step_succ hinv _ n
    rw [hMarked]
    exact monomial_final_problem_step hBasic hinv T
      (iteratedSequence hinv T n) ih

theorem min_boundary_card_ne_zero_before_stable (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (n : ℕ) (hn : n < stableLength hinv T) :
    minBoundaryCardinality (finalProblem T (iteratedSequence hinv T n)).ideal
        (finalProblem T (iteratedSequence hinv T n)).mult
        (finalProblem T (iteratedSequence hinv T n)).boundary ≠ 0 := by
  refine min_boundary_card_ne_zero_of_admissible T (iteratedSequence hinv T n) ?_
  exact admissible_before_stop_index hinv T.structureMap2 T.ideal T.mult T.boundary n hn

private theorem final_problem_step_eq (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hMarked : MarkedBlowupSequenceData.BoundaryCenterAdmissible s) :
    finalProblem T (MarkedBlowupSequenceData.boundaryCenterStep hinv s) =
      selectedBoundaryBlowup (finalProblem T s) := by
  have hlen := MarkedBlowupSequenceData.boundary_center_step_length_of_adm hinv s hMarked
  have hobj := MarkedBlowupSequenceData.boundary_center_step_obj_succ hinv s hMarked
  have hIdealStep := MarkedBlowupSequenceData.boundary_center_step_ideal_succ hinv s hMarked
  have hBoundaryStep2 := MarkedBlowupSequenceData.boundary_center_step_boundary_succ hinv s hMarked
  have hProjStep2 := MarkedBlowupSequenceData.boundary_center_step_proj_succ hinv s hMarked
  simp only [finalProblem]
  rw [hlen, hIdealStep, hBoundaryStep2, hProjStep2]
  simp only [Category.assoc]
  exact @problem_mk_eq_of_scheme_eq T.base T.instField _ _ hobj _ _ _ _

private theorem exists_length_stable_aux (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    ∃ n : ℕ, MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have hAllSteps : ∀ n : ℕ, MarkedBlowupSequenceData.BoundaryCenterAdmissible (iteratedSequence hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, MonomialInvariant.IsMonomialOnOrderLocus
      (finalProblem T (iteratedSequence hinv T n)) :=
    fun n => monomial_final_problem_iterate hBasic hinv T hT n
  have hBoundaryCard : ∀ n : ℕ,
      minBoundaryCardinality (finalProblem T (iteratedSequence hinv T n)).ideal
        (finalProblem T (iteratedSequence hinv T n)).mult
        (finalProblem T (iteratedSequence hinv T n)).boundary ≠ 0 :=
    fun n => min_boundary_card_ne_zero_of_admissible T (iteratedSequence hinv T n) (hAllSteps n)
  have hmono : ∀ n : ℕ, finalProblem T (iteratedSequence hinv T (n + 1)) =
      selectedBoundaryBlowup (finalProblem T (iteratedSequence hinv T n)) := by
    intro n
    have hIterSucc2 : iteratedSequence hinv T (n + 1) =
        MarkedBlowupSequenceData.boundaryCenterStep hinv (iteratedSequence hinv T n) :=
      MarkedBlowupSequenceData.iterate_boundary_center_step_succ hinv
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) n
    rw [hIterSucc2]
    exact final_problem_step_eq hinv T (iteratedSequence hinv T n) (hAllSteps n)
  have hdim : ∀ n : ℕ,
      schemeDimNat (finalProblem T (iteratedSequence hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : iteratedSequence hinv T 0 = trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary :=
        MarkedBlowupSequenceData.iterate_boundary_center_step_zero hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)
      have hSchemeZero : (finalProblem T (iteratedSequence hinv T 0)).scheme = T.scheme := by
        rw [final_problem_scheme, h0, trivialMarkedData_obj]
      exact le_of_eq (congrArg schemeDimNat hSchemeZero)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (selected_blowup_dim_le hBasic (hloc n) (hBoundaryCard n)) ih
  have hDimDecrease : ∀ n : ℕ,
      monomialDescentMeasure T.dim (finalProblem T (iteratedSequence hinv T (n + 1))) <
        monomialDescentMeasure T.dim (finalProblem T (iteratedSequence hinv T n)) := by
    intro n
    have h' : minBoundaryCardinality (selectedBoundaryBlowup (finalProblem T (iteratedSequence hinv T n))).ideal
        (selectedBoundaryBlowup (finalProblem T (iteratedSequence hinv T n))).mult
        (selectedBoundaryBlowup (finalProblem T (iteratedSequence hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact hBoundaryCard (n + 1)
    rw [hmono n]
    exact selected_blowup_measure_lt hBasic (hloc n) (hBoundaryCard n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      monomialDescentMeasure T.dim (finalProblem T (iteratedSequence hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (monomialDescentMeasure T.dim
        (finalProblem T (iteratedSequence hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact hDimDecrease n
  exact main (monomialDescentMeasure T.dim (finalProblem T (iteratedSequence hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem min_boundary_card_eq_zero_at_stable (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    minBoundaryCardinality (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).ideal
        (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).mult
        (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).boundary = 0 := by
  by_contra hNonzero
  have hStopData := stable_at_boundary_center_stop_index hinv T.structureMap2 T.ideal T.mult T.boundary
    (exists_length_stable_aux hBasic hinv T hT)
  have hnot := (MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv
    (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) (stableLength hinv T)).mp hStopData
  exact hnot (admissible_of_min_boundary_card_ne_zero hBasic T
    (iteratedSequence hinv T (stableLength hinv T))
    (monomial_final_problem_iterate hBasic hinv T hT
      (stableLength hinv T)) hNonzero)

theorem not_admissible_at_stable (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    ¬ MarkedBlowupSequenceData.BoundaryCenterAdmissible (iteratedSequence hinv T (stableLength hinv T)) := by
  intro h
  have h0 : minBoundaryCardinality (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).ideal
      (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).mult
      (finalProblem T (iteratedSequence hinv T (stableLength hinv T))).boundary = 0 :=
    min_boundary_card_eq_zero_at_stable hBasic hinv T hT
  exact min_boundary_card_ne_zero_of_admissible T
    (iteratedSequence hinv T (stableLength hinv T)) h h0

theorem length_stable_at_stable_length (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) (stableLength hinv T) := by
  refine (MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) (stableLength hinv T)).mpr ?_
  exact not_admissible_at_stable hBasic hinv T hT

theorem exists_length_stable (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (hT : MonomialInvariant.IsMonomialOnOrderLocus T) :
    ∃ n : ℕ, MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) n :=
  ⟨stableLength hinv T, length_stable_at_stable_length hBasic hinv T hT⟩

theorem algorithm_length_eq_stable (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) :
    (boundaryCenterAlgorithm hinv T).length = stableLength hinv T := by
  rw [boundary_center_algorithm_eq, MarkedBlowupSequenceData.toPrincipalization_length, boundary_center_sequence_length]

theorem algorithm_length_zero_of_empty_locus (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      orderLocus T.ideal T.mult = ∅ → (boundaryCenterAlgorithm hinv T).length = 0 := by
  intro T hT hcs
  have hBoundaryCard : minBoundaryCardinality T.ideal T.mult T.boundary = 0 :=
    min_zero_of_order_locus_empty hT.valid hcs
  have hFinalEq : finalProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) = T := by
    rw [final_problem_eq_of_length T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) 0
      (trivialMarkedData_length T.structureMap2 T.ideal T.mult T.boundary)]
    exact ResolutionProblem.mk_congr2 T.scheme T.mult (Category.id_comp T.structureMap2)
      (trivialMarkedData_ideal T.structureMap2 T.ideal T.mult T.boundary 0)
      (trivialMarkedData_boundary T.structureMap2 T.ideal T.mult T.boundary 0)
  have hns : ¬ MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) := by
    intro hMarked
    have h := min_boundary_card_ne_zero_of_admissible T
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hMarked
    rw [hFinalEq] at h
    exact h hBoundaryCard
  have hResidualZero : MarkedBlowupSequenceData.boundaryCenterStopIndexFrom hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) = 0 :=
    MarkedBlowupSequenceData.stop_index_from_zero_of_not_adm hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hns
  rw [algorithm_length_eq_stable]
  exact (stop_index_eq_from_trivial hinv T.structureMap2 T.ideal T.mult T.boundary).trans hResidualZero

theorem algorithm_sequence_valid (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      MarkedBlowupSequence.isResolved (boundaryCenterAlgorithm hinv T) := by
  intro T hT
  have hFinalStandard : MonomialInvariant.IsMonomialOnOrderLocus
      (finalProblem T (iteratedSequence hinv T (stableLength hinv T))) :=
    monomial_final_problem_iterate hBasic hinv T hT (stableLength hinv T)
  have hResidualZero := min_boundary_card_eq_zero_at_stable hBasic hinv T hT
  have hcs := order_locus_empty_of_min_zero hBasic hFinalStandard hResidualZero
  refine (MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top _).mpr ?_
  rw [boundary_center_algorithm_eq, MarkedBlowupSequenceData.toPrincipalization_finalIdeal]
  exact hcs

private theorem support_comap_eqToHom_nonempty {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (hIndexJ : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := hIndexJ
  exact ⟨x, Scheme.IdealSheafData.mem_support_comap_iff.mpr (by simpa using hx)⟩

theorem algorithm_center_support_nonempty (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (boundaryCenterAlgorithm hinv T).length,
        (((boundaryCenterAlgorithm hinv T).center i).support :
          Set ↥((boundaryCenterAlgorithm hinv T).obj2 i)).Nonempty := by
  intro T hT i hi
  rw [algorithm_length_eq_stable] at hi
  have hlen : i < boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := hi
  have hs := monomial_final_problem_iterate hBasic hinv T hT i
  have hBoundaryCard := min_boundary_card_ne_zero_before_stable hinv T i hlen
  have hNonzero : ((selectedBoundaryCenter (finalProblem T (iteratedSequence hinv T i)).ideal
      (finalProblem T (iteratedSequence hinv T i)).mult
      (finalProblem T (iteratedSequence hinv T i)).boundary).support :
      Set ↥(finalProblem T (iteratedSequence hinv T i)).scheme).Nonempty := by
    rw [selected_center_support_eq_union hBasic hs hBoundaryCard]
    exact selected_component_union_nonempty hBasic hs hBoundaryCard
  have hsupp : ((MarkedBlowupSequenceData.terminalBoundaryCenter (iteratedSequence hinv T i)).support :
      Set ↥((iteratedSequence hinv T i).obj (iteratedSequence hinv T i).length)).Nonempty := hNonzero
  rw [boundary_center_algorithm_eq, MarkedBlowupSequenceData.toPrincipalization_center,
    boundary_center_sequence_center hinv T.structureMap2 T.ideal T.mult T.boundary i hlen]
  exact support_comap_eqToHom_nonempty
    (boundary_center_sequence_obj hinv T.structureMap2 T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (MarkedBlowupSequenceData.terminalBoundaryCenter (iteratedSequence hinv T i)) hsupp

private theorem terminal_center_subset_boundary (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (i : ℕ) (hi : i < stableLength hinv T) :
    ((MarkedBlowupSequenceData.terminalBoundaryCenter (iteratedSequence hinv T i)).support :
        Set ↥((iteratedSequence hinv T i).obj (iteratedSequence hinv T i).length)) ⊆
      ⋃ D ∈ (iteratedSequence hinv T i).boundary (iteratedSequence hinv T i).length,
        ((D.support : Set ↥((iteratedSequence hinv T i).obj (iteratedSequence hinv T i).length))) :=
  selected_center_subset_boundary_union hBasic
    (monomial_final_problem_iterate hBasic hinv T hT i)
    (min_boundary_card_ne_zero_before_stable hinv T i hi)

theorem algorithm_center_subset_boundary (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (boundaryCenterAlgorithm hinv T).length,
        ↑((boundaryCenterAlgorithm hinv T).center i).support ⊆
          MarkedBlowupSequence.boundarySupport (boundaryCenterAlgorithm hinv T) i := by
  intro T hT i hi
  have hIndexLt5 : i < stableLength hinv T := by
    rwa [algorithm_length_eq_stable] at hi
  have hStepSpec := boundary_center_sequence_center hinv T.structureMap2 T.ideal T.mult T.boundary i hIndexLt5
  have hBoundarySeq := boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary i (Nat.le_of_lt hIndexLt5)
  rw [boundary_center_algorithm_eq]
  intro x hx
  rw [MarkedBlowupSequenceData.toPrincipalization_center, hStepSpec] at hx
  refine (MarkedBlowupSequence.mem_boundary_support_iff _ _ _).mpr ?_
  rw [MarkedBlowupSequenceData.toPrincipalization_boundary, hBoundarySeq]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (terminal_center_subset_boundary hBasic hinv T hT i hIndexLt5
        (Scheme.IdealSheafData.mem_support_comap_iff.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.mem_support_comap_iff.mpr hxD⟩

private theorem terminal_center_eq_selected {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : MarkedBlowupSequenceData p I m E) :
    MarkedBlowupSequenceData.terminalBoundaryCenter d =
      selectedBoundaryCenter (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem selected_center_comap_eqToHom {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    selectedBoundaryCenter (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (selectedBoundaryCenter J m E).comap (eqToHom h) := by
  subst h
  simp

theorem algorithm_center_eq_selected (hGeometry : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (boundaryCenterAlgorithm hinv T).length,
        (boundaryCenterAlgorithm hinv T).center i =
          selectedBoundaryCenter ((boundaryCenterAlgorithm hinv T).ideal i) T.mult
            ((boundaryCenterAlgorithm hinv T).boundary i) := by
  intro T _ i hi
  rw [algorithm_length_eq_stable hinv T] at hi
  have hi' : i < boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := hi
  have hle : i ≤ boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := boundary_center_sequence_obj hinv T.structureMap2 T.ideal T.mult T.boundary i hle
  rw [boundary_center_algorithm_eq, MarkedBlowupSequenceData.toPrincipalization_center,
    MarkedBlowupSequenceData.toPrincipalization_ideal, MarkedBlowupSequenceData.toPrincipalization_boundary,
    boundary_center_sequence_center hinv T.structureMap2 T.ideal T.mult T.boundary i hi',
    boundary_center_sequence_ideal hinv T.structureMap2 T.ideal T.mult T.boundary i hle,
    boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary i hle,
    terminal_center_eq_selected]
  exact (selected_center_comap_eqToHom hobj _ T.mult _).symm

private theorem min_boundary_card_comap_eqToHom {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    minBoundaryCardinality (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      minBoundaryCardinality J m E := by
  subst h
  simp

theorem algorithm_min_boundary_card_ne_zero (hGeometry : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (boundaryCenterAlgorithm hinv T).length,
        minBoundaryCardinality ((boundaryCenterAlgorithm hinv T).ideal i) T.mult
          ((boundaryCenterAlgorithm hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [algorithm_length_eq_stable] at hi
  have hlt : i < boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := hi
  have hle : i ≤ boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have hBoundaryCard : minBoundaryCardinality
      ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).ideal
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).length) T.mult
      ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).boundary
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    min_boundary_card_ne_zero_before_stable hinv T i hlt
  have hStepLe := min_boundary_card_comap_eqToHom
      (boundary_center_sequence_obj hinv T.structureMap2 T.ideal T.mult T.boundary i hle)
      ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).ideal
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).length) T.mult
      ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).boundary
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) i).length)
  rw [boundary_center_algorithm_eq, MarkedBlowupSequenceData.toPrincipalization_ideal,
    MarkedBlowupSequenceData.toPrincipalization_boundary,
    boundary_center_sequence_ideal hinv T.structureMap2 T.ideal T.mult T.boundary i hle,
    boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary i hle]
  intro h0
  exact hBoundaryCard (hStepLe.symm.trans h0)

private theorem boundary_monomial_comap_eqToHom {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (hFinalStandard : ∀ y ∈ orderLocus J m, MonomialInvariant.IsBoundaryMonomialAt F J y)
    (x : ↥X) (hx : x ∈ orderLocus (J.comap (eqToHom h)) m) :
    MonomialInvariant.IsBoundaryMonomialAt (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ orderLocus J m := by simpa using hx
  simpa using hFinalStandard x hx'

theorem algorithm_boundary_monomial (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i ≤ (boundaryCenterAlgorithm hinv T).length,
        ∀ x ∈ orderLocus ((boundaryCenterAlgorithm hinv T).ideal i) T.mult,
          MonomialInvariant.IsBoundaryMonomialAt ((boundaryCenterAlgorithm hinv T).boundary i)
            ((boundaryCenterAlgorithm hinv T).ideal i) x := by
  intro T hT i hi
  have hIndexLt5 : i ≤ boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := by
    rwa [algorithm_length_eq_stable] at hi
  have hStepAux := boundary_center_sequence_ideal hinv T.structureMap2 T.ideal T.mult T.boundary i hIndexLt5
  have hBoundarySeq := boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary i hIndexLt5
  have hFinalStandard : ∀ y ∈ orderLocus ((iteratedSequence hinv T i).ideal
        (iteratedSequence hinv T i).length) T.mult,
      MonomialInvariant.IsBoundaryMonomialAt
        ((iteratedSequence hinv T i).boundary (iteratedSequence hinv T i).length)
        ((iteratedSequence hinv T i).ideal (iteratedSequence hinv T i).length) y :=
    (monomial_final_problem_iterate hBasic hinv T hT i).localBoundaryCondition
  rw [boundary_center_algorithm_eq]
  intro x hx
  rw [MarkedBlowupSequenceData.toPrincipalization_ideal, hStepAux] at hx
  rw [MarkedBlowupSequenceData.toPrincipalization_ideal, MarkedBlowupSequenceData.toPrincipalization_boundary, hStepAux, hBoundarySeq]
  refine boundary_monomial_comap_eqToHom _ _ _ T.mult ?_ x hx
  exact hFinalStandard

theorem algorithm_center_condition (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (boundaryCenterAlgorithm hinv T).length,
        CenterCondition ((boundaryCenterAlgorithm hinv T).obj2 i)
          (MarkedBlowupSequence.stageStructureMap (boundaryCenterAlgorithm hinv T) i)
          ((boundaryCenterAlgorithm hinv T).ideal i) T.mult
          (MarkedBlowupSequence.boundarySupport (boundaryCenterAlgorithm hinv T) i)
          ((boundaryCenterAlgorithm hinv T).center i) := by
  intro T hT i hi
  exact CenterCondition.basic2
    (algorithm_center_subset_boundary hBasic hinv T hT i hi)

private theorem restricted_le_of_aux {n n' : ℕ} {a : MonomialInvariant.Invariant3 n} {b : MonomialInvariant.Invariant3 n'}
    (h : MonomialInvariant.Invariant3.LexLT a b) : MonomialInvariant.Invariant3.Le a b := by
  unfold MonomialInvariant.Invariant3.Le
  exact Or.inl h

private theorem comap_eqToHom_refl {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem map_comap_eqToHom_refl {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem weight_le_comap_eqToHom {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : MonomialInvariant.Invariant3.Le (MonomialInvariant.ofIdeal J m E) (MonomialInvariant.ofIdeal J' m E')) :
    MonomialInvariant.Invariant3.Le
      (MonomialInvariant.ofIdeal (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (MonomialInvariant.ofIdeal (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [map_comap_eqToHom_refl rfl E, map_comap_eqToHom_refl rfl E',
    comap_eqToHom_refl rfl J, comap_eqToHom_refl rfl J']
  exact hle

theorem algorithm_weight_monotone (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ t : ℕ, t + 1 < (boundaryCenterAlgorithm hinv T).length →
        (MonomialInvariant.ofIdeal ((boundaryCenterAlgorithm hinv T).ideal t) T.mult
            ((boundaryCenterAlgorithm hinv T).boundary t)).Le
          (MonomialInvariant.ofIdeal ((boundaryCenterAlgorithm hinv T).ideal (t + 1)) T.mult
            ((boundaryCenterAlgorithm hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [algorithm_length_eq_stable hinv T] at ht
  have hSuccLtStop : t + 1 < boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary := ht
  have hLtStop : t < boundaryCenterStopIndex hinv T.structureMap2 T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt hSuccLtStop
  have hMarked : MarkedBlowupSequenceData.BoundaryCenterAdmissible (iteratedSequence hinv T t) :=
    admissible_before_stop_index hinv T.structureMap2 T.ideal T.mult T.boundary t hLtStop
  have hIterSucc : iteratedSequence hinv T (t + 1) =
      MarkedBlowupSequenceData.boundaryCenterStep hinv (iteratedSequence hinv T t) :=
    MarkedBlowupSequenceData.iterate_boundary_center_step_succ hinv
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) t
  have hTop : finalProblem T (iteratedSequence hinv T (t + 1)) =
      selectedBoundaryBlowup (finalProblem T (iteratedSequence hinv T t)) := by
    rw [hIterSucc]
    exact final_problem_step_eq hinv T (iteratedSequence hinv T t) hMarked
  have hloc := monomial_final_problem_iterate hBasic hinv T hT t
  have hBoundaryCard := min_boundary_card_ne_zero_before_stable hinv T t hLtStop
  have hStepAt := min_boundary_card_ne_zero_before_stable hinv T (t + 1) hSuccLtStop
  have hProgress := selected_blowup_zero_or_progress hBasic hloc hBoundaryCard
  rw [← hTop] at hProgress
  have hlt : MonomialInvariant.Invariant3.LexLT
      (MonomialInvariant.ofIdeal (finalProblem T (iteratedSequence hinv T t)).ideal T.mult
        (finalProblem T (iteratedSequence hinv T t)).boundary)
      (MonomialInvariant.ofIdeal (finalProblem T (iteratedSequence hinv T (t + 1))).ideal T.mult
        (finalProblem T (iteratedSequence hinv T (t + 1))).boundary) := by
    rcases hProgress with h | h
    · exact absurd h hStepAt
    · exact h
  have hle := restricted_le_of_aux hlt
  rw [boundary_center_algorithm_eq,
    MarkedBlowupSequenceData.toPrincipalization_ideal, MarkedBlowupSequenceData.toPrincipalization_ideal,
    MarkedBlowupSequenceData.toPrincipalization_boundary, MarkedBlowupSequenceData.toPrincipalization_boundary,
    boundary_center_sequence_ideal hinv T.structureMap2 T.ideal T.mult T.boundary t (Nat.le_of_lt hLtStop),
    boundary_center_sequence_ideal hinv T.structureMap2 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt hSuccLtStop),
    boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary t (Nat.le_of_lt hLtStop),
    boundary_center_sequence_boundary hinv T.structureMap2 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt hSuccLtStop)]
  exact weight_le_comap_eqToHom _ _ T.mult _ _ _ _ hle

structure BoundaryCenterSpec (F : ResolutionAlgorithm.{u}) : Prop where
  dimensionInduction :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ MarkedBlowupSequence.boundarySupport (F T) i
  cert :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (F T).length,
        CenterCondition ((F T).obj2 i) (MarkedBlowupSequence.stageStructureMap (F T) i) ((F T).ideal i) T.mult
          (MarkedBlowupSequence.boundarySupport (F T) i) ((F T).center i)
  center_eq :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (F T).length,
        (F T).center i = selectedBoundaryCenter ((F T).ideal i) T.mult ((F T).boundary i)
  stageProperty :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (F T).length, minBoundaryCardinality ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  centerValid :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (MonomialInvariant.ofIdeal ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (MonomialInvariant.ofIdeal ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  centerProperty :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ orderLocus ((F T).ideal i) T.mult,
          MonomialInvariant.IsBoundaryMonomialAt ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).obj2 i)).Nonempty
  output_satisfies_requirement :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      MarkedBlowupSequence.isResolved (F T)
  invariance :
    ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      orderLocus T.ideal T.mult = ∅ → (F T).length = 0

theorem boundary_center_algorithm_spec (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) : BoundaryCenterSpec (boundaryCenterAlgorithm hinv) :=
  { dimensionInduction :=
      algorithm_center_subset_boundary hBasic hinv
    cert := algorithm_center_condition hBasic hinv
    center_eq := algorithm_center_eq_selected hBasic hinv
    stageProperty := algorithm_min_boundary_card_ne_zero hBasic hinv
    centerValid := algorithm_weight_monotone hBasic hinv
    centerProperty := algorithm_boundary_monomial hBasic hinv
    center_nonempty := algorithm_center_support_nonempty hBasic hinv
    output_satisfies_requirement := algorithm_sequence_valid hBasic hinv
    invariance := algorithm_length_zero_of_empty_locus hinv }

end SchemeGeometry

end
