/- Reading edition
Shows that coefficientwise integral q-expansions for polynomial-valued functions hold for
the constant one and are closed under products, powers and integer polynomial evaluation.
-/

module
public import P.Consequences.I.IntegralQExpansionClosureMirrorPart2
public import P.Consequences.P.PolynomialQExpansionIntegralityPart3

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem coeffwise_const_one :
    HasCoeffQExpansionsIn (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using coeffwise_C (σ := σ) (HasQExpansionIn.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem HasCoeffQExpansionsIn.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : HasCoeffQExpansionsIn N S.toAddSubgroup P) (hQ : HasCoeffQExpansionsIn N I Q) :
    HasCoeffQExpansionsIn N I fun τ => P τ * Q τ := by
  classical
  intro m
  change HasQExpansionIn N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact HasQExpansionIn.sum2 _ fun x _ =>
    HasQExpansionIn.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem HasCoeffQExpansionsIn.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : HasCoeffQExpansionsIn N I P) (hQ : HasCoeffQExpansionsIn N S.toAddSubgroup Q) :
    HasCoeffQExpansionsIn N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem HasCoeffQExpansionsIn.pow (hN : 0 < N) (hP : HasCoeffQExpansionsIn N S.toAddSubgroup P) (n : ℕ) :
    HasCoeffQExpansionsIn N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using coeffwise_const_one (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem HasCoeffQExpansionsIn.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, HasCoeffQExpansionsIn N S.toAddSubgroup (h i)) :
    HasCoeffQExpansionsIn N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact coeffwise_C (HasQExpansionIn.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end ArithmeticResults
