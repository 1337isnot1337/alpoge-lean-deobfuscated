/- Reading edition
Studies local parameters at paired branches, proving unit valuations, strict inequalities
at swapped places, invariance of parameter plus a sign times the swapped one, and
membership facts for symmetrized index sets.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace SignedParameterGeneratorBounds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem order_zero_eq_zero2 {k K : Type} [Field k] [Field K] [Algebra k K] (x : Place5 k K) : x.order3 (0 : K) = 0 := by
  unfold Place5.order3
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold Place5.idealOrder2
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem upperTail_zero_of_mem (x : Place5 Ω F) {a : F} (ha : a ∈ x.R) : x.OrderAtLeast3 0 a := by
  right
  unfold Place5.order3
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem sign_mem_localRing {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.CoordPolynomial β := by
  have hWitness : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : Place5 Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => upperTail_zero_of_mem x (hR x), hWitness _, hWitness _⟩

theorem mul_self_eq_one_of_eq_one_or_neg_one {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem valuation_par_eq_one {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b M) (β : S.ComponentPlace) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.regularMem β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, order_zero_eq_zero2] at h1
  exact absurd h1 zero_ne_one

theorem valuation_swap_par_lt_one {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b M) {β : S.ComponentPlace}
    (hβ : β ∈ S.nodeSupport2) : M.v β.1 (M.par (S.other4 β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, valuation_par_eq_one hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem valuation_eq_one_of_eq_one_or_neg_one (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem valuation_par_add_sign_eq_one {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b M) {β : S.ComponentPlace}
    (hβ : β ∈ S.nodeSupport2) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.other4 β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.other4 β)) < M.v β.1 (M.par β) := by
    rw [map_mul, valuation_eq_one_of_eq_one_or_neg_one _ hω, one_mul, valuation_par_eq_one hM β]
    exact valuation_swap_par_lt_one hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, valuation_par_eq_one hM β]

theorem red_par_add_sign_eq {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b M) {β : S.ComponentPlace}
    (hβ : β ∈ S.nodeSupport2) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.other4 β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.other4 β)) < 1 := by
    rw [map_mul, valuation_eq_one_of_eq_one_or_neg_one _ hω, one_mul]
    exact valuation_swap_par_lt_one hM hβ
  rw [hM.mulLe β.1 _ _ (valuation_par_eq_one hM β).le hlt.le, (hM.regularMem β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : NodalConfiguration L} (P : Finset S.ComponentPlace) : Finset S.ComponentPlace := P ∪ P.image S.other4

theorem mem_both_iff {S : NodalConfiguration L} (P : Finset S.ComponentPlace) (β : S.ComponentPlace) : β ∈ both P ↔ β ∈ P ∨ S.other4 β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.other4 β, h, S.mapEq β⟩⟩
  rw [← h, S.mapEq]
  exact hγ

theorem mem_paired_iff_swap_ne {S : NodalConfiguration L} (β : S.ComponentPlace) : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  unfold NodalConfiguration.nodeSupport2
  rw [Set.Finite.mem_toFinset]
  rfl

theorem mem_paired_of_mem_both {S : NodalConfiguration L} {P : Finset S.ComponentPlace} (hP : P ⊆ S.nodeSupport2) {β : S.ComponentPlace} (h : β ∈ P ∨ S.other4 β ∈ P) :
    β ∈ S.nodeSupport2 := by
  rcases h with h | h
  · exact hP h
  · have h' := (mem_paired_iff_swap_ne _).mp (hP h)
    rw [S.mapEq] at h'
    exact (mem_paired_iff_swap_ne _).mpr fun e => h' e.symm

theorem mem_both_swap_iff {S : NodalConfiguration L} {P : Finset S.ComponentPlace} {β : S.ComponentPlace} :
    (S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) ↔ (β ∈ P ∨ S.other4 β ∈ P) := by
  rw [S.mapEq, or_comm]

end SignedParameterGeneratorBounds

open _root_.ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.SignedParameterGeneratorBounds in
theorem branch_ideal_proof : SignedParameterBoundsOfInputs := by
  intro k hk L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.underlying_model_of_model hB hM
  have hWitness : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact valuation_par_add_sign_eq_one hM (mem_paired_of_mem_both hP h) hω
    · exact map_one _
  have hqNeZero : ∀ β, q β ≠ 0 := fun β h0 => by
    have := hWitness β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hParDual : ∀ β, M.normalizedReductionOrder Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.other4 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_both_iff P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact hWitness β
      rw [hK.reduceUnit β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), red_par_add_sign_eq hM (mem_paired_of_mem_both hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_both_iff P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.constZero β 1 one_ne_zero
  have hValOne : ∀ x : Place5 Ω F, x.order3 (1 : F) = 0 := fun x => by
    simpa using k.saturated_of_lift_base.valZero Ω F x 1 one_ne_zero
  refine ⟨⟨hqNeZero, fun β => ?_, fun i P₁ P₂ => by rw [hWitness ⟨i, P₁⟩, hWitness ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.other4 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_both_swap_iff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.mapEq]
      have hParNeZero : M.par β + ω * M.par (S.other4 β) ≠ 0 := by
        have := hqNeZero β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.other4 β) + ω * M.par β = ω * (M.par β + ω * M.par (S.other4 β)) := by
        rw [mul_add, ← mul_assoc, mul_self_eq_one_of_eq_one_or_neg_one hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self hParNeZero, mul_one]
      exact sign_mem_localRing M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (mem_both_swap_iff.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact sign_mem_localRing M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : Place5 Ω F | x.order3 (q β) ≠ 0}.Finite := fun β => by
      simpa using ((hk.mul L Ω F t hB X b S M hM).1 (q β) (hqNeZero β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_both_iff P _).mpr h')), hValOne] at hx
    exact hx rfl
  ·
    set D := componentDivisor M q i with hD
    have hDCases : ∀ P' : Place5 L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.ComponentPlace) ∈ both P) := by
      intro P'
      rw [hD]
      unfold componentDivisor Divisor2.ofFunctionOrZero
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, hParDual ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have hSumDef : componentDegree M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases hDCases P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold NodalConfiguration.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.ComponentPlace)) ?_ ?_
      · intro P' hP'
        rcases hDCases P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_paired_of_mem_both hP ((mem_both_iff P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [hSumDef, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
