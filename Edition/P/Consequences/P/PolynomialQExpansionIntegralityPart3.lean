/- Reading edition
Shows that polynomial-valued functions with coefficientwise integral q-expansions are
closed under addition, subtraction, finite sums, renaming, and scaling by integers, and
contain variables and constants.
-/

module
public import P.Consequences.A.AdditiveClosureOfShiftedQExpansionsPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem mul_mem_scaledSubgroup {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ multipleSubgroup S l) :
    x * y ∈ multipleSubgroup S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem HasCoeffQExpansionsIn.add (hP : HasCoeffQExpansionsIn N I P) (hQ : HasCoeffQExpansionsIn N I Q) :
    HasCoeffQExpansionsIn N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem HasCoeffQExpansionsIn.sub2 (hP : HasCoeffQExpansionsIn N I P) (hQ : HasCoeffQExpansionsIn N I Q) :
    HasCoeffQExpansionsIn N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).sub2 (hQ m)

theorem HasCoeffQExpansionsIn.sum2 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, HasCoeffQExpansionsIn N I (P i)) : HasCoeffQExpansionsIn N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using HasQExpansionIn.sum2 s fun i hi => h i hi m

theorem coeffwise_X (i : σ) : HasCoeffQExpansionsIn N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact HasQExpansionIn.const S.one_mem
  · exact HasQExpansionIn.const S.zero_mem

theorem coeffwise_C {f : ℍ → ℂ} (hf : HasQExpansionIn N I f) :
    HasCoeffQExpansionsIn N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact HasQExpansionIn.const I.zero_mem

theorem HasCoeffQExpansionsIn.natCast_mul2 (l : ℕ) (hP : HasCoeffQExpansionsIn N S.toAddSubgroup P) :
    HasCoeffQExpansionsIn N (multipleSubgroup S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, hBetaProp, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul hBetaProp
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem HasCoeffQExpansionsIn.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : HasCoeffQExpansionsIn N I P) :
    HasCoeffQExpansionsIn N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact HasQExpansionIn.const I.zero_mem

end ArithmeticResults
