/- Reading edition
Shows that integer polynomial evaluations stay in an intermediate field and bounds the
algebraic size and field membership of a derivation applied to an element algebraic over
an independent family.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialBasisReduction
open MvPolynomial ArithmeticCore.V.Vojta

theorem aeval_mem_intermediateField2 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem deriv_mem_and_algOfSize {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ AlgOfSize2 g y (D (y i))) {x : K} (hx : x ∈ L) (hs : AlgOfSize2 g y x) :
    D x ∈ L ∧ AlgOfSize2 (G g) y (D x) := by
  let B : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : Size2.DerivationSizeBound G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : Size2.HasFiniteDegreeSteps G) B g x hs
  have hElimMem : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := FieldDerivations.map_aeval_of_intertwining (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have hPderivNe : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have hDxEq : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff hPderivNe]
    linear_combination -hchain
  rw [hDxEq]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (aeval_mem_intermediateField2 L _ hElimMem _) (hD i).1))
    (aeval_mem_intermediateField2 L _ hElimMem _)

end ArithmeticResults.LogCotangent2.DifferentialBasisReduction
