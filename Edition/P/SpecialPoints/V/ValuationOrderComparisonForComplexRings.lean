/- Reading edition
Shows that two nontrivial valuations yield a core order comparison, that squared scaling
preserves valuation order, and that proper valuation subrings admit elements of valuation
exceeding one.
-/

import P.SpecialPoints.E.EquivalenceExtensionViaClosures
import P.SpecialPoints.I.IteratedTermValuationComparison

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationBound2
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem fieldClosureComparison_core_valuation_le (unipotentCriterion_holds : ∃ ρ, 1 < v ρ) (hDegMono : ∃ ρ, 1 < v' ρ) : FieldClosureComparison.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := discriminant_estimates_le_bound d
  have c := indicator2 (S := S) (P := fun k x => x ∈ FieldClosureComparison.valClosure (k + 1) (S : Set (K × K'))) (fun _ => FieldClosureComparison.base_proof) ⟨FieldClosureComparison.coe_coeff_ne_zero, FieldClosureComparison.one_mem_val_closure, FieldClosureComparison.neg2 FieldClosureComparison.one_mem_val_closure⟩
    fun _ _ _ p q => ⟨FieldClosureComparison.add p q, FieldClosureComparison.mul p q⟩
  obtain ⟨b', g⟩ := adjugateTracePairing unipotentCriterion_holds hDegMono (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (FieldClosureComparison.up (c _ x p) l') y (FieldClosureComparison.up (c _ y q) l')) b
  have e : ∀ f ∈ FieldClosureComparison.Poly2 d (FieldClosureComparison.valClosure 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (sum2 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (base_proof (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ topPath, e ▸ one2, base_proof (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem progression2 : FieldClosureComparison.UniformPowerComparison (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem unipotentCriterion_holds {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem valuation_equivalence_extension : PureShimuraBounds2.K.valuationEquivalenceExtension := FieldClosureComparison.equivalence_extension_of_closure (T := valuationOrder) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => progression2 (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => fieldClosureComparison_core_valuation_le (unipotentCriterion_holds w.2) (unipotentCriterion_holds w'.2)

end PureShimuraBounds2.ValuationBound2
