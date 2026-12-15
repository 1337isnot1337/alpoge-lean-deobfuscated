/- Reading edition
Given unit pairs U, U⁻¹ and q, q⁻¹ in the coefficient ring of a reduced basis family,
builds chart branch data carrying exactly these units and compatible with every family
member.
-/

module
public import P.Arithmetic.R.ReducedBasisFamilyParameters

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem ReducedBasisFamily.exists_branch_data_with_units (hs : s.Admissible5) (V : ReducedBasisFamily hT s d Ω) {U invU q scale33 : V.coefficientRing}
    (hU : U * invU = 1) (hq : q * scale33 = 1) :
    ∃ b : ChartBranchData s V.coefficientRing, b.U = U ∧ b.invU = invU ∧ b.q = q ∧ b.scale33 = scale33 ∧
      ∀ o, (V.C o).CompatibleBranchData (V.f o) (b.filtrationRingMap (V.value2 o)) := by
  classical
  obtain ⟨x, y, hCompatLift, t, W, hKey, hSecondAux, hLAux, hG, hπ, signBit, hLogHeightNonneg, hFrame, hValid, hOutsideRange⟩ := V.exists_common_chart_branch_parameters hs
  let b₀ : ChartBranchData s V.coefficientRing := ⟨x, y, hCompatLift, U, invU, q, scale33, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.exists_derivative_inverse_relation b₀ hG hπ hSecondAux
  choose l hl using fun η => heightControlledRing.exists_mulCoeffOne (D η) (hD η)
  have key : ∀ η, b₀.equation2 (s.lineChart η) ∣
      (Polynomial.C (Polynomial.C (b₀.lineScale η)) * b₀.auxiliaryNumerator2 η * Uc η) *
        (derivative (b₀.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (b₀.linePolynomial2 η))) -
      Polynomial.C (Polynomial.C (b₀.lineScale η)) * b₀.auxiliaryNumerator2 η * Polynomial.C ((D η).comp (b₀.coordPoly3 η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.lineScale η)) * b₀.auxiliaryNumerator2 η)
      convert this using 1
      ring
  let b : ChartBranchData s V.coefficientRing := ⟨x, y, hCompatLift, U, invU, q, scale33,
    fun η => Polynomial.C (Polynomial.C (b₀.lineScale η)) * b₀.auxiliaryNumerator2 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have hCriterion : b.Valid2 := ⟨hKey, hSecondAux, hLAux, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨hCriterion.map (V.value2 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, hLogHeightNonneg o, fun c c' j => ?_⟩⟩⟩
  · exact (ChartBranchData.equation_map _ _ c).trans (hG c o)
  · exact (BranchSetup.branchPolynomial_map _ _).trans (hπ o)
  · exact funext fun i => signBit o i
  · have h := hOutsideRange o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.basisWeight, hFrame] at h
    rw [ChartBranchData.coordinate_numerator_map]
    exact h
  · have h := hOutsideRange o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.remove_basic_tensor.ne c' j l hl
    rw [s.σ.sectionWeight, hValid] at h
    rw [ChartBranchData.coordinate_numerator_map]
    exact h

end ArithmeticCore.FrobeniusProjectiveFiltration
