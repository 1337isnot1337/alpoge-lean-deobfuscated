/- Reading edition
Proves harmonic theta pairings are linear and expand on squarefree monomials into sums of
products of theta derivatives, by writing them as absolutely summable lattice series.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.AbelianHeights.T.ThetaSeriesSummability

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial

namespace HarmonicPairingExpansion

variable {g M : ℕ}

def harmonicTerm (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    thetaExpTerm τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    thetaExpTerm τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem harmonicPairing_eq_tsum (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M)
    (P : MvPolynomial (Fin g) ℂ) : harmonicPairing τ c P = ∑' n, harmonicTerm τ c P n := rfl

def thetaDerivTerm (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  multisetMonomial s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    thetaExpTerm τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem thetaDeriv_eq_tsum (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : ThetaCharacteristic g M) :
    weightedThetaSeries2 s M τ 0 e = ∑' n, thetaDerivTerm s τ e n := by
  unfold weightedThetaSeries2 weightedShiftedThetaSum thetaDerivTerm
  simp only [Pi.zero_apply, zero_add]

theorem summable_norm_thetaDerivTerm (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (e : ThetaCharacteristic g M) : Summable fun n => ‖thetaDerivTerm s τ e n‖ :=
  summable_norm_weighted_term s hτ _ _

theorem harmonicTerm_prod_X {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    harmonicTerm τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (thetaDerivTerm (t.val.map l) τ c.1 n.1 * thetaDerivTerm ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [harmonicTerm, thetaDerivTerm, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [multisetMonomial, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem summable_harmonicTerm_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M) :
    Summable (harmonicTerm τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (harmonicTerm_prod_X s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (summable_norm_thetaDerivTerm _ hτ _)
    (summable_norm_thetaDerivTerm _ hτ _)).mul_left _

theorem harmonicTerm_add (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M)
    (P Q : MvPolynomial (Fin g) ℂ) : harmonicTerm τ c (P + Q) = harmonicTerm τ c P + harmonicTerm τ c Q := by
  funext n
  simp only [harmonicTerm, map_add, Pi.add_apply]
  ring

theorem harmonicTerm_C_mul (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : harmonicTerm τ c (C a * P) = fun n => a * harmonicTerm τ c P n := by
  funext n
  simp only [harmonicTerm, map_mul, eval_C]
  ring

theorem monomial_eq_C_mul_prod_X (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem summable_harmonicTerm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (c : ThetaCharacteristic g M × ThetaCharacteristic g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (harmonicTerm τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [monomial_eq_C_mul_prod_X, harmonicTerm_C_mul]
    exact (summable_harmonicTerm_prod _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [harmonicTerm_add]
    exact hP.add hQ

end HarmonicPairingExpansion

open HarmonicPairingExpansion in
theorem harmonic_pairing_expansion : HarmonicPairingExpansion := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [harmonicPairing_eq_tsum, harmonicPairing_eq_tsum, harmonicPairing_eq_tsum, harmonicTerm_add]
    exact (summable_harmonicTerm hτ c P).tsum_add (summable_harmonicTerm hτ c Q)
  · rw [harmonicPairing_eq_tsum, harmonicPairing_eq_tsum, smul_eq_C_mul, harmonicTerm_C_mul, smul_eq_mul]
    exact tsum_mul_left
  · rw [harmonicPairing_eq_tsum, funext (harmonicTerm_prod_X s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (summable_norm_thetaDerivTerm _ hτ _)
      (summable_norm_thetaDerivTerm _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, thetaDeriv_eq_tsum, thetaDeriv_eq_tsum,
      tsum_mul_tsum_of_summable_norm (summable_norm_thetaDerivTerm _ hτ _) (summable_norm_thetaDerivTerm _ hτ _)]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
