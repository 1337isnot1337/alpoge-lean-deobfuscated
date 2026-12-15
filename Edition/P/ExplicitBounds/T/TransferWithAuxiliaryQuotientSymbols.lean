/- Reading edition
Extends bounded vanishing transfer to auxiliary symbols represented by polynomial
quotients with invertible specialized denominators and checks agreement of named point
coordinates.
-/

import P.ExplicitBounds.E.EvaluationTupleBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds
open Fintype (card)

namespace QuotientSymbolTransfer

private theorem evalSplit_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalParamsAndVars c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def reassocSum {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem transfer_with_quotient_symbols (hB : PolynomialBoundProperties) (hIQ : QuotientVanishingTransfer) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (baseCoeffs : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hCompCoEq : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evalParamsAndVars (Sum.elim baseCoeffs c') x (den f) ≠
        0 ∧
      evalParamsAndVars (Sum.elim baseCoeffs c') x (den f) * q (sym f) = evalParamsAndVars (Sum.elim baseCoeffs c') x (num
          f))
    (hunit : ∀ f, IsUnit (evalParamsAndVars cS (v ∘ co) (den f)) ∧
      v (sym f) * evalParamsAndVars cS (v ∘ co) (den f) = evalParamsAndVars cS (v ∘ co) (num f))
    (hEvalCompatibility : ∀ h, Bounded2 (2 * (F + 1) * (card Ψ * e + 1)) h → evalParamsAndVars (Sum.elim baseCoeffs c') x h =
        0 →
      evalParamsAndVars cS (v ∘ co) h = 0) :
    PreservesBoundedRelations F (Sum.elim baseCoeffs (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim baseCoeffs c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← evalSplit_eq_aeval, ← evalSplit_eq_aeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← evalSplit_eq_aeval, ← evalSplit_eq_aeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← evalSplit_eq_aeval] at h0 ⊢
      exact hEvalCompatibility h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim baseCoeffs c') x) (q ∘ sym) ∘ reassocSum =
      Sum.elim baseCoeffs (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hCompCoEq l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ reassocSum =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 F (rename (reassocSum (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem transferred_named_coord_eq (hB : PolynomialBoundProperties) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : RationalTangentSystem σ r} {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (hNameCompatibility : AdmissibleNamedPoint 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hCompCoEq : q ∘ co = x)
    (hEvalCompatibility : PreservesBoundedRelations (combinedDegreeBound3 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := combinedDegreeBound3 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, combinedDegreeBound3]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P →
      Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg ColumnExchange.x hNameCompatibility.names) l
  have hQCoEqX : q (co l) = x l := congrFun hCompCoEq l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact hQCoEqX.trans hx.symm
    have := hEvalCompatibility _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := hNameCompatibility.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have hZSubYBound : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF hZSubYBound
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans hQCoEqX.symm)
    have := hEvalCompatibility P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end QuotientSymbolTransfer

open QuotientSymbolTransfer in
theorem assemble_quotient_symbol_transfer : QuotientSymbolTransfer := by
  intro hB hIQ hE hC hAuxCondition hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' auxIndex x V A ν q num den
      co sym hM
    hCompCoEq hNameCompatibility hsym S _ c T Θ v hI hP hT hunit hEvalCompatibility
  have hCoordBound := transfer_with_quotient_symbols hB hIQ (combinedDegreeBound3 (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ auxIndex) q v co sym num den
    hCompCoEq hsym hunit hEvalCompatibility
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (transferred_named_coord_eq hB hNameCompatibility hCompCoEq hCoordBound (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ auxIndex ∘ Sum.inl) T v hNameCompatibility hCoordBound hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ auxIndex ∘ Sum.inl) v hNameCompatibility hCoordBound hu,
    hAuxCondition hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ auxIndex ∘ Sum.inl) v hNameCompatibility hCoordBound hu⟩

end ArithBounds.ProjectiveEstimates.TransferCertificate
