/- Reading edition
Shows that specializing the distinguished variable of an integer polynomial at a field
element commutes with evaluation in any algebra over that field.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

theorem aeval_eq_aeval_specialise {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (specialise2 θ q) := by
  unfold specialise2
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

theorem aeval_specialise_option {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval x (specialise2 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  have h : ((fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) ∘ some) = x := rfl
  rw [aeval_eq_aeval_specialise θ q (fun o => o.elim (algebraMap k L θ) x) rfl, h]

end ArithmeticResults.GeneratedCotangent2
