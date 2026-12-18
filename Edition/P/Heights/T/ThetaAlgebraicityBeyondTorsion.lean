/- Reading edition
Uses polynomial equations for joint projective images and invariance under field
embeddings to extend algebraicity of theta values from torsion to represented points.
Warning: `curve_valuation_ratio_cases` proves the theta algebraicity statement from torsion.
No curve, valuation, or ratio case appears in it.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.A.AlgebraicDefinabilityOfProjectiveImages
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements
import P.Heights.S.SpanningSubgroupsAndProjectiveDescent
set_option autoImplicit false

namespace CanonicalHeights2.P
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K
theorem ThetaRelation.exists_equations_for_projective_image {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (hQuasiPeriodic : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) AlgebraicIntegers), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (VanishesOnScalings (e.comp (algebraMap AlgebraicIntegers AlgNumbers)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.consequence_of_common_and_shared
  obtain ⟨⟨C, cp, hC⟩, de⟩ := ThetaRelation.localShiftPoint B.localShiftPoint.2
  have hAnalytic : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => analyticOnNhd_of_differentiableOn2 isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : MultiCone (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticOnNhd_of_differentiableOn2 isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.hFderivInj z t c q⟩
  obtain ⟨S, hS⟩ := co.exists_defining_polynomials_of_auxiliary hAnalytic (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := hQuasiPeriodic _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact VanishesOnScalings.curve_valuation_ratio_cases hAnalytic (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem ThetaRelation.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (hQuasiPeriodic : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := ThetaRelation.exists_equations_for_projective_image B e d ne hQuasiPeriodic al
  have k := (VanishesOnScalings.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem curve_valuation_ratio_cases : CanonicalHeights2.ThetaAlgebraicityFromTorsion := by
  intro g G _ e Λ u B I I' hI instFintypeRight H H' ϑ hTheta y t t' ne hy inj al z a m
  have hQuasiPeriodic : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, hTheta (z + l) = c • hTheta z := fun l q z =>
    ⟨(t.remaining_condition l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.remaining_condition l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have hTorsion : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), hTheta z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine ThetaRelation.embed2 (fun x h => Transcendence.K.mem_base_of_galois_fixed 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @ThetaRelation.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) hI instFintypeRight) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ hTheta) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (hQuasiPeriodic l q z)) (fun z n p q => Bool.forall_bool.2 (hTorsion z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (hTheta z i)) = c • hTheta w := h true
  obtain ⟨c'', q⟩ := (hQuasiPeriodic _ (neg_mem (inj z w _ (ThetaRelation.eq_smul_of_map_eq_smul_and_fixed s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end CanonicalHeights2.P
