/- Reading edition
Under the stated auxiliary hypothesis, derives a uniform degree bound for equations
cutting out prime algebraic graphs admitting a nontrivial relation of bounded degree.
-/

import P.SpecialSubvarieties.U.UniformGraphRelationDegrees
import P.SpecialPoints.D.DegreeTruncatedIdealsAndNormalPositions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open MvPolynomial Set PureShimuraBounds2.K.SupportingConsequences
variable {Ω m : Type} [Fintype m] (x : Ω → m → ℂ)
theorem cut2 (he : ∀ R, ∃ h, SyzygyDegreeBound ℂ R h) (N : ℕ) : ∃ c, ∀ φ (P : Ideal (MvPolynomial (Option m) ℂ)), P.IsPrime → zeroLocus ℂ P = range (optionVector2 x φ) →
    HasBoundedRelation4 x φ N → ∀ z, (∀ R : MvPolynomial (Option m) ℂ, R.totalDegree ≤ c → (∀ v, aeval (optionVector2 x φ v) R = 0) → aeval z R = 0) →
      z ∈ range (optionVector2 x φ) := by
  obtain ⟨T, t⟩ := IsNoetherian.noetherian (vanishingIdeal ℂ {z : Option m → ℂ | z ∘ some ∈ range x})
  obtain ⟨e, e1, e2⟩ : ∃ e, N + 3 ≤ e ∧ ∀ f ∈ T, f.totalDegree ≤ e := ⟨_, le_self_add, fun f u => le_add_left (Finset.le_sup u)⟩
  generalize hr : Fintype.card (Option m) = r
  obtain ⟨k, K⟩ := he (r + e ^ 8 ^ r * (e ^ 8 ^ r + e ^ 8 ^ r + e ^ 8 ^ r))
  refine ⟨k + e ^ 8 ^ r, fun φ P p z ⟨R, d, hRdComp, s, v, n⟩ y h => ?_⟩
  have mp : ∀ f, f ∈ P ↔ ∀ v, aeval (optionVector2 x φ v) f = 0 := fun f => by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, z, mem_vanishingIdeal_iff, forall_mem_range]
  obtain ⟨Q, q, le⟩ := Ideal.exists_minimalPrimes_le (I := .span (insert R T) ⊔ ⊥) (J := P) (sup_le (Ideal.span_le.2 (insert_subset
    ((mp R).2 hRdComp) fun f u => (mp f).2 fun v => mem_vanishingIdeal_iff.1 (t.le (Ideal.subset_span u)) _ ⟨v, rfl⟩)) bot_le)
  have := q.1.1
  obtain ⟨r', r1, hQRep⟩ := (chain_of_normal (normalPosition_bot.mono (show 1 ≤ e by omega)) (forall_mem_insert.2 ⟨by omega, e2⟩) (by omega)).2 Q q
  rw [hr] at r1 hQRep
  have l := le_sup_left.trans q.1.2
  have hAevalRename : ∀ a v, aeval (optionVector2 x φ v) (rename some a) = eval (x v) a := fun a v => by rw [aeval_rename]; rfl
  obtain ⟨i, u⟩ : ∃ i, eval (x v) ((optionEquivLeft ℂ m R).coeff i) ≠ 0 := by_contra fun u => n (by
    change eval (fun o => Option.elim o s (x v)) R = 0
    rw [optionEquivLeft_elim_eval, show Polynomial.map (eval (x v)) (optionEquivLeft ℂ m R) = 0 from Polynomial.ext fun i =>
      (Polynomial.coeff_map _ i).trans (not_not.1 fun w => u ⟨i, w⟩), Polynomial.eval_zero])
  have l' : P ≤ Q := le_of_coeff_not_mem le (fun a w => l (Ideal.span_mono (subset_insert _ _) (t.ge (mem_vanishingIdeal_iff.2 fun y ⟨v, w'⟩ => by
    rw [aeval_rename, ← w', ← (mp _).1 w v, hAevalRename]; rfl)))) (l (Ideal.subset_span (mem_insert _ _)))
      fun w => u ((hAevalRename _ v).symm.trans ((mp _).1 (le w) v))
  rw [← z]
  refine zeroLocus_anti_mono (l'.trans (exists_injective_to_complex K hQRep (le_add_right r1) le_add_self).le) ?_
  rw [Lower, zeroLocus_span]
  exact fun f w => h f w.2 ((mp f).1 (le w.1))
end ShimuraComponentBounds.HasBoundedDenominator
