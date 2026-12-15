/- Reading edition
Shows that embedding a bounded polynomial with bounded degree stays bounded, converts size
bounds into explicit degree and coefficient bounds, and concludes that the projection cone
meets the stated size bound.
-/

module
public import P.AbelianHeights.P.ProjectionLiftConeConstruction
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta Fintype

namespace projectionCone_bounded

theorem bounded_mono204 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P := (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_mul58 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_polyToMv {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, Bounded2 g (q.coeff i)) : Bounded2 (g + k + (k + 1)) (polyToMv q) := by
  rw [polyToMv, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((polynomial_bound_properties2 (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact bounded_mul58 ((polynomial_bound_properties2 σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (bounded_mono204 (by omega) (bounded_pow ((polynomial_bound_properties2 (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem degree_coeff_le_of_bounded {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.lt_two_pow2 L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end projectionCone_bounded

open projectionCone_bounded in
public theorem projectionCone_bounded_holds : projectionCone_bounded := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨hSizeFirst, hF, hΔ, hnum, -, -, -⟩ := π.size
  have hNPow : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have hCardN : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have hLtPow : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.lt_two_pow2 _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have hMulLe : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := bounded_polyToMv hF.1 hF.2
  have hnA := fun o => bounded_polyToMv (hnum o).1 (hnum o).2
  have hDerivDeg : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have hDerivBounded : ∀ i, Bounded2 (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine bounded_mul58 (hF.2 (i + 1)) ((polynomial_bound_properties2 (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.lt_two_pow2 s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (polynomial_bound_properties2 (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := bounded_mul58 ((polynomial_bound_properties2 (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (bounded_polyToMv hDerivDeg hDerivBounded)
  refine ⟨{polyToMv π.F}, fun _ => π.F, by
      show Ideal.span (({polyToMv π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {polyToMv π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans hNPow), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = polyToMv π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact degree_coeff_le_of_bounded hA (by omega) hNPow
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => degree_coeff_le_of_bounded (hF.2 k) (by omega) hNPow⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact hCardN
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact degree_coeff_le_of_bounded (bounded_pow (bounded_mul58 (hnA _) (hnA _)) m) (by nlinarith) hNPow
  · exact degree_coeff_le_of_bounded hD (by omega) hNPow
  · exact degree_coeff_le_of_bounded hA (by omega) hNPow

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
