/- Reading edition
Defines the coordinate map and supremum norm on coefficient vectors and proves that the
span norm equals the induced quotient norm, deriving the gauge input from the affine shift
input.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace gauge_from_mass_input

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def finsetLinearCombination (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def supValuation (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem ext_apply_mem (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = finsetLinearCombination S v := by
  rw [finsetLinearCombination, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [ext_apply_mem S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem le_supValuation (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ supValuation b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem map_top_linearCombination_eq_span (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (finsetLinearCombination S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, finsetLinearCombination, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    spanGauge b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (hWitness : finsetLinearCombination S v = φ)
    (hq : supValuation b S v = quotientNorm2 (supValuation b S) (finsetLinearCombination S) ⊤ φ) :
    spanGauge b (S : Set Y) φ = quotientNorm2 (supValuation b S) (finsetLinearCombination S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← hWitness, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [ext_apply_mem S v hs]; exact le_supValuation b S v _
  · refine le_csInf ⟨supValuation b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => le_supValuation b S v _, ?_⟩ ?_
    · rw [← hWitness, finsetLinearCombination, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, hqMem, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, hqMem i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : finsetLinearCombination S w = φ := by
        rw [hs, finsetLinearCombination, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : supValuation b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), finsetLinearCombination S v = φ ∧ supValuation b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end gauge_from_mass_input

theorem gauge_from_mass_input : GaugeFromMassInput := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have hUnitWeights : ∀ j : S, IsRealizedWeight (fun _ : NormalizedPlace L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (hasFiniteDegreeSteps_zero : IsAdmissiblePlaceFunction (0 : NormalizedPlace L t → ℝ)) using 1
      funext b
      simp [size2]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) hUnitWeights).1
  have hd : ∀ b : NormalizedPlace L t, weightedSupNorm2 (fun (_ : S) _ => (1 : ℝ≥0)) b = gauge_from_mass_input.supValuation b.1 S := by
    intro b
    funext z
    simp [weightedSupNorm2, gauge_from_mass_input.supValuation]
  have hA' : HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => gauge_from_mass_input.supValuation b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have hSpanMem : ∀ b : NormalizedPlace L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      spanGauge b.1 (S : Set Y) φ = quotientNorm2 (gauge_from_mass_input.supValuation b.1 S) (gauge_from_mass_input.finsetLinearCombination S) ⊤ φ ∧
      ∃ v : S → Ω, gauge_from_mass_input.finsetLinearCombination S v = φ ∧
        gauge_from_mass_input.supValuation b.1 S v = quotientNorm2 (gauge_from_mass_input.supValuation b.1 S) (gauge_from_mass_input.finsetLinearCombination S) ⊤ φ := by
    intro b φ hφ
    rw [← gauge_from_mass_input.map_top_linearCombination_eq_span] at hφ
    obtain ⟨v, -, hWitness, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).quotient2 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨gauge_from_mass_input.eq b.1 S φ v hWitness hq, v, hWitness, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).shift_div_gen_eq _ (gauge_from_mass_input.finsetLinearCombination S) ⊤ hA').1
    rw [gauge_from_mass_input.map_top_linearCombination_eq_span] at hQ
    exact hQ.congr fun b φ hφ => ((hSpanMem b φ hφ).1).symm
  · obtain ⟨heq, v, hWitness, hq⟩ := hSpanMem b φ hφ
    refine ⟨gauge_from_mass_input.ext S v, fun s hs => ?_, by rw [gauge_from_mass_input.sum_ext, hWitness]⟩
    rw [gauge_from_mass_input.ext_apply_mem S v hs]
    exact (gauge_from_mass_input.le_supValuation b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact gauge_from_mass_input.le b.1 S c r hc

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
