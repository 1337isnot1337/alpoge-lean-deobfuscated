/- Reading edition
Shows that a nonzero polynomial of exact weight below p yields a nonzero polynomial of
controlled weight in its derivative ideal that avoids a chosen top coordinate.
-/

module
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans
import P.CoordinateModels.W.WittDerivationsAsSplitGadgets

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def derivativeIdeal (c : ℝ) (Q : CoordPolynomial K dep) : Ideal (CoordPolynomial K dep) :=
  Ideal.span {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ x = D p K I Q}

theorem exists_eliminant_top_coord [CharP K p] [Infinite K] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ exactWeight p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ derivativeIdeal p 1 Q ∧
      Q₁ ∈ supported K {u : CoordIndex dep | u ≠ y} := by
  open OneVariableSplitting in
  obtain ⟨x, hx, hxp⟩ := exists_deriv_pow_eq_pderiv (p := p) (K := K) hy hy0
  have hdx : indexWeight p 1 (Finsupp.single x 1) = coordWeight p x := by simp [multiIndexWeight_single]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : IsSplitGadget T := conj_isSplitGadget hy x
  have hIterDeriv (g : Polynomial (IsAdapted K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← toPoly_fromPoly g, conj_iterate, hxp, toPoly_pderiv]
  have hIterTheta (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    conj_iterate _ i Q
  have hThetaNe : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (fromPoly_toPoly (y := y) Q).symm)
  have hDegLe : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      hThetaNe (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := mem_exactWeight_iff.1 (toPoly_coeff_mem_exactWeight hγ (θ K y Q).natDegree) a ha
    have h2 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, coordWeight_last_slot hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast hDegLe.trans_lt hp
  haveI : CharP (IsAdapted K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    CoordPolynomial K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * coordWeight p x - i), fun h =>
    hT.chartMatrix_det_ne_zero hIterDeriv hThetaNe hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine det_mem_exactWeight (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, hIterTheta]
    convert toPoly_coeff_mem_exactWeight (y := y) (deriv_pow_mem_exactWeight hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, coordWeight_last_slot hy]
  · have hGammaNonneg : 0 ≤ γ := (Nat.cast_nonneg _).trans hDegLe
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (coord_weight_pos (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hGammaNonneg
  · obtain ⟨g, hg⟩ := exists_det_eq_combination fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.natDegree_iterate_le (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [fromPoly_C, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, hIterTheta, fromPoly_toPoly]
    refine Ideal.mul_mem_left _ _ (deriv_pow_mem_ideal_span _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(coord_weight_pos (p := p) x).le]

end AuxiliaryTheory.CoordinateModels.WittPolynomials
