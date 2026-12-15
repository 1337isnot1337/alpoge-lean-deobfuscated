/- Reading edition
Shows that an algebraic size bound survives a ring homomorphism and an injective
enlargement of the parameter family by renaming the witnessing polynomial.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace AlgOfSizeMapExtend

theorem bounded_rename_of_injective20 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : Bounded2 g H) : Bounded2 g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem bounded_mono128 {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : Bounded2 g H) :
    Bounded2 g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end AlgOfSizeMapExtend

open AlgOfSizeMapExtend in
theorem alg_of_size_map_extend : AlgOfSizeMapExtend := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, bounded_mono128 hg (bounded_rename_of_injective20 (Option.map_injective he) hErrorBound), ?_⟩
  · exact fun h => hHNonneg (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have hComp : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, hComp]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, hHx, map_zero] at h
    exact h.symm

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
