/- Reading edition
Shows that every multivariate integer polynomial admits a size bound and that polynomial,
quotient and algebraic size bounds persist under enlargement.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem bounded_mono157 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exists_bounded3 {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, Bounded2 g p := by
  set s := ∑ a ∈ p.support, (p.coeff a).natAbs
  refine ⟨p.totalDegree + s, Nat.le_add_right _ _, ?_⟩
  calc s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (p.totalDegree + s) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonzero, heq⟩ := hx
  exact ⟨a, b, bounded_mono157 h ha, bounded_mono157 h hb, hNonzero, heq⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono157 h hb, hz⟩

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
