/- Reading edition
Combines polynomial estimates with the assumed condition on a system of equations to bound
each coordinate relative to the distinguished coordinates.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private theorem polynomial_bound_mono {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize2 e y x) : AlgOfSize2 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, polynomial_bound_mono hee hb, hz⟩

private theorem bounded_X4 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem le_growth_iterate2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have hPowBound8 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have hGood := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem coordinate_size_bounds_of_lift : RegularSystemBoundOfDependence := by
  classical
  intro G G' hL hSetAux hHeightEstimates g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, Bounded2 g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact polynomial_bound_mono hg (bounded_X4 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using polynomial_bound_mono hg (bounded_X4 i)
      · simpa [hi] using hρ i hi
  have key := hSetAux ι F T ρ x (X l) (G g) hx (hHeightEstimates g ι _ hcard hb)
  rw [aeval_X] at key
  exact alg_of_size_mono2 ((le_growth_iterate2 hL.1 g).trans (hL.2 g)) key

end ArithmeticCore.V.Vojta.Size2
