/- Reading edition
Specializes a general subobject score-splitting hypothesis to sandwiched integer-step
tower intersections, bounding the score at width 3S + 1 minus a logarithmic error by S
generic-fiber step scores plus the score at width 2S + 1.
-/

module
public import P.ZeroEstimates.C.CoordinateSplittingDegreeBounds
public import P.ZeroEstimates.E.ExpansionComapDegreeShift
public import P.ZeroEstimates.T.TowerIntersectionEvalRowImage
public import P.ZeroEstimates.I.IntegerStepGenericFiberAndHeight

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace CellComplex
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem joint_vertex_score_le_steps_add_tail {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.Generated G →
      h.normalizedDegreeScore G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.normalizedDegreeScore (cellClosure h i G) + h.normalizedDegreeScore (shiftComap h q G))
    (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.StepSandwich E s W)
    {N : ℕ} (hN : ∀ v, LocalModels.IsIntegerStep (E.z v) (N * s v)) (t : ℕ) :
    h.normalizedDegreeScore (jointVertexSub E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.normalizedDegreeScore ((E.eval2 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.normalizedDegreeScore (jointVertexSub E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (jointVertexSub_generated E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := shiftComap_jointVertexSub E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have hHEq : h.normalizedDegreeScore (shiftComap h sg (jointVertexSub E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalizedDegreeScore (jointVertexSub E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.normalizedDegreeScore (cellClosure h i (jointVertexSub E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalizedDegreeScore ((E.eval2 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := shiftComap_jointVertexSub E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have hDegreeAux := map_evalRow_jointVertexSub_eq_step E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [cellClosure, hte, coordMatrix_eq_evalRow, hDegreeAux]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [hHEq, Finset.sum_congr rfl hgr] at key
  exact key

end CellComplex
end ZeroEstimates.Field
