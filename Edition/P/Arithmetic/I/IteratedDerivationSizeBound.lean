/- Reading edition
Proves that applying a list of derivations with size-bounded action on base coordinates to
a size-bounded element increases the algebraic size bound by at most the list length in
growth iterates.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
open ArithmeticCore.Complete2 ArithmeticCore.V.Vojta

private lemma bounded_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono h hb, hz⟩

private lemma le_growth_iterate2 {G : ℕ → ℕ} (hG : Good G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem iter_deriv_alg_of_size {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, AlgOfSize2 b τ (d l (τ j))) {h : K} (hh : AlgOfSize2 b τ h) (L : List (Fin n)) :
    AlgOfSize2 (G^[L.length] b) τ (iterDeriv d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := le_growth_iterate2 hG b L.length
    let E : IndependentParameterField := { K := K, τ := Fin n, y := τ, indep := hτ }
    have hFrameCond : E.StructuralData (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => alg_of_size_mono hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (iterDeriv d L h) hFrameCond ih

end ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
