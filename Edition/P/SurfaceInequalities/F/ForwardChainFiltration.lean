/- Reading edition
Defines an inductive chain of subspaces built by forward steps that accumulate a divisor
and a quadratic energy. Shows adjoining a vector outside a subspace raises the rank by
one.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive ForwardChain2 (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (G : Finset W) (D : RationalDivisor K) :
    Submodule K W → RationalDivisor K → ℝ → Prop
  | bot : ForwardChain2 L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : RationalDivisor K} {r : ℝ} {w : W} {M : RationalDivisor K} : ForwardChain2 L Ω B G D A c r →
      IsLeadingDivisor L Ω G A w M → ForwardChain2 L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrank_sup_span_of_not_mem {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v hWitness
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hWitness.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ hWitness.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem exists_full_forward_chain : ApproxClosureReduction2 := by
  intro hHelper inf_span_comparison L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D hD
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, ForwardChain2 L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have hANeBot : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, hwMem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hANeBot
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have hWNotMemInfKer : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hwMem))
        intro v hWitness
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem hWitness (A.smul_mem _ hwMem), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrank_sup_span_of_not_mem hWNotMemInfKer
      rw [hsup, hA] at hr
      obtain ⟨c, r, hWitness⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (hHelper L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 hD hWNotMemInfKer
      exact ⟨_, _, hsup ▸ hWitness.step hM⟩
  have hinv : ∀ {A c r}, ForwardChain2 L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      ForwardChain2 L Ω B G D A₀ c₀ r₀ ∧ IsLeadingDivisor L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step hWitness hs => exact Or.inr ⟨_, _, _, _, _, hWitness, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, IsLeadingDivisor L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', ForwardChain2 L Ω B G D A c r →
      ForwardChain2 L Ω B G D A c' r' → LinearlyEquivalent L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨LinearlyEquivalent.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrank_sup_span_of_not_mem s₁.1
    have hSpecS := finrank_sup_span_of_not_mem s₂.1
    rw [← heq] at hSpecS
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (hHelper L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.sub2 LinearlyEquivalent.rfl), ?_⟩
      rw [e, LinearlyEquivalent.both hB (hM.sub2 LinearlyEquivalent.rfl) (hM.sub2 LinearlyEquivalent.rfl)]
    have hAOneLeSup : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have hATwoLeSup : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have hNotAOneLeATwo : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have hSecondNotLeFirst : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, hUMemFirst, hUNotMemSecond⟩ := SetLike.not_le_iff_exists.mp hNotAOneLeATwo
    obtain ⟨diffElem, hVMemSecond, hVNotMemFirst⟩ := SetLike.not_le_iff_exists.mp hSecondNotLeFirst
    have hSupSpanV : A₁ ⊔ K ∙ diffElem = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le hAOneLeSup ((Submodule.span_singleton_le_iff_mem _ _).mpr (hATwoLeSup hVMemSecond)))
      (by rw [finrank_sup_span_of_not_mem hVNotMemFirst]; omega)
    have hSupSpanU : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le hATwoLeSup ((Submodule.span_singleton_le_iff_mem _ _).mpr (hAOneLeSup hUMemFirst)))
      (by rw [finrank_sup_span_of_not_mem hUNotMemSecond]; omega)
    have hSupEqSpan : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le hAOneLeSup hATwoLeSup)
      (hSupSpanV ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hVMemSecond) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [hSupEqSpan] at hdim
    have hUNotMemInf : u₁ ∉ A₁ ⊓ A₂ := fun h => hUNotMemSecond h.2
    have hVNotMemInf : diffElem ∉ A₁ ⊓ A₂ := fun h => hVNotMemFirst h.1
    have hInfSupEqAOne : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hUMemFirst))
      (by rw [finrank_sup_span_of_not_mem hUNotMemInf]; omega)
    have hInfSupEqATwo : A₁ ⊓ A₂ ⊔ K ∙ diffElem = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hVMemSecond))
      (by rw [finrank_sup_span_of_not_mem hVNotMemInf]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (hHelper L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 hD hUNotMemInf
    obtain ⟨N₂, t₂⟩ := (hHelper L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) diffElem).1 hD (by rw [hInfSupEqAOne]; exact hVNotMemFirst)
    obtain ⟨N₃, t₃⟩ := (hHelper L Ω K t x ht hx W G (A₁ ⊓ A₂) diffElem).1 hD hVNotMemInf
    obtain ⟨N₄, t₄⟩ := (hHelper L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ diffElem) u₁).1 hD (by rw [hInfSupEqATwo]; exact hUNotMemSecond)
    obtain ⟨hS, hBe⟩ := inf_span_comparison L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ diffElem N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have hStepOne := v₀.step t₁
    rw [hInfSupEqAOne] at hStepOne
    have hStepThree := v₀.step t₃
    rw [hInfSupEqATwo] at hStepThree
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ hStepOne
    obtain ⟨hIHFirst, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ hStepThree
    rw [hInfSupEqAOne] at t₂
    rw [hInfSupEqATwo] at t₄
    have m1 := (hHelper L Ω K t x ht hx W G A₁ w₁).2 M₁ diffElem N₂ s₁ t₂ hSupSpanV.symm
    have hMTwoRel := (hHelper L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, hSupSpanU])
    have L1 : LinearlyEquivalent L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.sub2 LinearlyEquivalent.rfl)
    have L2 : LinearlyEquivalent L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := hIHFirst.add (hMTwoRel.sub2 LinearlyEquivalent.rfl)
    have hSumRel : LinearlyEquivalent L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := LinearlyEquivalent.rfl.add (hS.toMvPolynomial3.sub2 LinearlyEquivalent.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at hSumRel
    refine ⟨L1.trans (hSumRel.trans L2.symm), ?_⟩
    have hBDiagOneEq : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := LinearlyEquivalent.both hB (m1.sub2 LinearlyEquivalent.rfl) (m1.sub2 LinearlyEquivalent.rfl)
    have hBDiagTwoEq : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := LinearlyEquivalent.both hB (hMTwoRel.sub2 LinearlyEquivalent.rfl) (hMTwoRel.sub2 LinearlyEquivalent.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := LinearlyEquivalent.both hB hS.toMvPolynomial3 LinearlyEquivalent.rfl
    rw [e1, e2, hBDiagOneEq, hBDiagTwoEq]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr hChain16 using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨hD, ?_, ?_⟩⟩
  · rcases hinv (hChain16 ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (hChain16 (A ⊔ K ∙ w)) ((hChain16 A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.sub2 (LinearlyEquivalent.rfl : LinearlyEquivalent L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
