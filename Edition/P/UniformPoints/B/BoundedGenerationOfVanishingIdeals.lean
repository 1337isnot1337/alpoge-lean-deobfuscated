/- Reading edition
Works with polynomials over the algebraic closure of ℚ, iterated growth bounds, and
kernels of evaluation maps, and proves that a boundedly generated ideal sits under a
boundedly generated prime inside such a kernel.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.G.GenericPointsInLargeFields
import P.AdditionalResults.B.BoundedPolynomialMonotonicity

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationDerivation.Y
open MvPolynomial Filter
open Coordinates4 (Qbar)
open ImportedFramework (BoundedDefectTuple U KernelConsequences productCoeff)
open BoundContext (defectIdeal)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra Qbar K]
abbrev polyQbar (ι : Type) := MvPolynomial ι Qbar

def iteratedBound (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem iterated_bound_succ (G : ℕ → ℕ) (c k : ℕ) : iteratedBound G c (k + 1) = U 30 (G (iteratedBound G c k)) := Function.iterate_succ_apply' _ _ _

def VanishesToOrder (g : ℕ) (t : ι → K) : Set (polyQbar ι) := {P | productCoeff g P ∧ aeval t P = 0}

theorem mem_vanishing_set_iff {g : ℕ} {t : ι → K} {P : polyQbar ι} : P ∈ VanishesToOrder g t ↔ productCoeff g P ∧ aeval t P = 0 := Iff.rfl

theorem mem_eval_kernel_iff {t : ι → K} {P : polyQbar ι} : P ∈ defectIdeal Qbar t ↔ aeval t P = 0 := RingHom.mem_ker

theorem eval_kernel_isPrime (t : ι → K) : (defectIdeal Qbar t).IsPrime := RingHom.ker_isPrime _

theorem prime_height_le_card (p : Ideal (polyQbar ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem exists_bounded_prime_between (hClosureBounds3 : ImportedFramework.tupleAndIdealClosureBounds) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (polyQbar ι)}
    (hI : KernelConsequences (G m) I) (ht : I ≤ defectIdeal Qbar t) :
    ∃ q : Ideal (polyQbar ι), q.IsPrime ∧ I ≤ q ∧ KernelConsequences (U 30 (G m)) q ∧ q ≤ defectIdeal Qbar t := by
  haveI := eval_kernel_isPrime t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((hClosureBounds3 K ι Empty (G m) hc).2.1 I hI q hq).mono (ImportedFramework.uniform_mono (by omega) le_rfl), hqt⟩

theorem generic_point_principle_of_framework (hClosureBounds3 : ImportedFramework.tupleAndIdealClosureBounds) : UniformPoints2.Y.heightNoetherNormalization := by
  intro K ι _ _ _ _ _ G hGMono hG t
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hCardLeIteratedBound : ∀ k, card ι ≤ iteratedBound G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [iterated_bound_succ]; exact ih.trans ((hG _).trans (ImportedFramework.le_U _ _))
  have hIteratedDichotomy : ∀ k : ℕ, (∃ n ≤ iteratedBound G (card ι) k, ∃ ξ : ι → K, BoundedDefectTuple n ξ ∧ ImportedFramework.FrameworkConditions (G n) (defectIdeal Qbar ξ) t) ∨
      ∃ p : Ideal (polyQbar ι), p.IsPrime ∧ KernelConsequences (iteratedBound G (card ι) (k + 1)) p ∧ p ≤ defectIdeal Qbar t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, hPrimeBound17, hqt⟩ := exists_bounded_prime_between hClosureBounds3 hG (hCardLeIteratedBound 0) (I := Ideal.span (VanishesToOrder (G (iteratedBound G (card ι) 0)) t))
        (ImportedFramework.KernelConsequences.of_dist_le2 rfl fun P hP => (mem_vanishing_set_iff.1 hP).1) (Ideal.span_le.2 fun P hP => mem_eval_kernel_iff.2 (mem_vanishing_set_iff.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [iterated_bound_succ]; exact hPrimeBound17
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, hpProp, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [iterated_bound_succ]; exact (hG _).trans (ImportedFramework.le_U _ _)
      · haveI := hp
        by_cases hg : ImportedFramework.FrameworkConditions (G (iteratedBound G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, defectIdeal Qbar η = p := gen Qbar K p
          refine Or.inl ⟨iteratedBound G (card ι) (k + 1), le_rfl, η, And.intro (hCardLeIteratedBound _) (by rw [hη]; exact hpI), ?_⟩
          show ImportedFramework.FrameworkConditions _ (defectIdeal Qbar η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, hEvalPZero, hPp⟩ : ∃ P : polyQbar ι, productCoeff (G (iteratedBound G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro hpProp fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | productCoeff (iteratedBound G (card ι) (k + 1)) P} := hpI
          have hI : KernelConsequences (G (iteratedBound G (card ι) (k + 1))) (p ⊔ Ideal.span (VanishesToOrder (G (iteratedBound G (card ι) (k + 1))) t)) :=
            ImportedFramework.KernelConsequences.of_dist_le2 ((congrArg (· ⊔ Ideal.span (VanishesToOrder (G (iteratedBound G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (mem_vanishing_set_iff.1 hQ).1)
          obtain ⟨q, hq, hIq, hPrimeBound17, hqt⟩ := exists_bounded_prime_between hClosureBounds3 hG (hCardLeIteratedBound (k + 1)) hI
            (sup_le hpProp (Ideal.span_le.2 fun Q hQ => mem_eval_kernel_iff.2 (mem_vanishing_set_iff.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (mem_vanishing_set_iff.2 ⟨hP, hEvalPZero⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [iterated_bound_succ]; exact hPrimeBound17
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases hIteratedDichotomy (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (prime_height_le_card p)) (by norm_cast <;> omega)

end UniformPoints2.ValuationDerivation.Y
