/- Reading edition
Transfers rational bounds to real casts, extracts dimension and bracket bounds, and
combines finitely many individual bounds into a uniform estimate.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.Decomposition3
open PureShimura2
variable {R : ℕ}
theorem real_bound_of_rat_block {q : ℚ} (h : (Condition q).p R) : flagWeightsSatisfy R (q : ℝ) := (polynomial_bound_of_rat_bound h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem certificateBoxes {D : Datum2} (h : (Condition D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(datum_bound_iff.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (datum_bound_iff.1 h).2.1.2 i j k⟩
theorem polynomial_bound_mono3 {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : productCoeff R P) (l : R ≤ R') : productCoeff R' P := ⟨h.1.trans l, (pointwiseTest P.coeff).mono h.2 l⟩
theorem exists_uniform_bound_of_fintype [Sc] {ι : Type} [Fintype ι] (S : KernelTestBounds) (k : ℕ) (f : ι → ℕ) (h : ∀ x, FieldInequalityAt S (Condition (f x)) k) : ExponentVector S k Condition fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end PureShimuraBounds2.WeightedTensor.Decomposition3
