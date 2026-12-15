/- Reading edition
Derives closure of bounded-size integer polynomials under subtraction, renaming and
coefficient extraction, and monotonicity of exceptional and bounded-quotient predicates,
then assembles a theta algebraicity relation from torsion data.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialAlgebraicStatements
import P.AdditionalResults.I.IntegralAlgebraicityAndIndependence
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SupplementaryConsequences.B
open MvPolynomial EffectiveAlgebra.Vojta EffectiveAlgebra.Nullstellensatz2 Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem bounded_mono183 (h : Bounded2 g P) (l : g ≤ g' := by omega) : Bounded2 g' P := (shiftedVertexProduct σ σ g g' P P).1 l h
theorem bounded_X7 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ 0 0 0 0).2.2.1 i
theorem bounded_C3 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ g 0 0 0).2.2.2.1 m h
theorem base_specialization : Bounded2 g (0 : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ g 0 0 0).2.1
theorem b1 : Bounded2 g (1 : MvPolynomial σ ℤ) := bounded_C3 Nat.one_le_two_pow
theorem bounded_sub6 (h : Bounded2 g P) (h' : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (shiftedVertexProduct σ σ g 0 P _).2.2.2.2.2.1 h ((shiftedVertexProduct σ σ g 0 Q 0).2.2.2.2.1 h')
theorem bounded_mul49 (h : Bounded2 g P) (h' : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (shiftedVertexProduct σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem bounded_rename23 (h : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) := (shiftedVertexProduct σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem bounded_coeff_optionEquiv {R : MvPolynomial (Option σ) ℤ} (h : Bounded2 g R) (j) : Bounded2 g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((shiftedVertexProduct σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem reductionDefect {f : σ → τ} (i : f.Injective) (h : Exceptional2 g (t ∘ f)) (l : g ≤ g') : Exceptional2 g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, bounded_mono183 (bounded_rename23 b f), (aeval_rename _ _ _).trans c⟩
theorem exceptional_mono3 (h : Exceptional2 g t) (l : g ≤ g') : Exceptional2 g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, bounded_mono183 b, c⟩
theorem quotOfSize_var (i : τ) [Nontrivial A] (l : 1 ≤ g) : QuotOfSize2 g t (t i) := ⟨X i, 1, bounded_mono183 (bounded_X7 i), b1, by simp, by simp⟩
theorem quotOfSize_of_comp (f : σ → τ) {a} (h : QuotOfSize2 g (t ∘ f) a) (l : g ≤ g') : QuotOfSize2 g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, bounded_mono183 (bounded_rename23 a f), bounded_mono183 (bounded_rename23 b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : BoundedSeminormKernelGenerators := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := degree_bound_of_annihilating_polynomials γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), bounded_mono183 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := relativeAlgebraicClosure Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (algebraicIndependent_iff2.2 i)
  · rwa [← aeval_mem_of_total_degree_le, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← aeval_mem_of_total_degree_le, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem StructuralData.alg_closed_points_very_dense (F : StructuralData g y w) (q : ∀ i, QuotOfSize2 k (Sum.elim y w) (u i)) (hDegLe4 : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : Exceptional2 (uniformCertificateBound M (k + 2)) u := by
  choose H H0 heightsBoundedBy hEval88 using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (rankStructure H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact bounded_mono183 (bounded_rename23 (heightsBoundedBy l) _)
    · exact bounded_mono183 (bounded_sub6 (bounded_mul49 (bounded_rename23 (bounded_coeff_optionEquiv (heightsBoundedBy l) _) _) (bounded_X7 _)) b1)
    · exact bounded_sub6 (bounded_mul49 (bounded_rename23 (hb i) _) (bounded_X7 _)) (bounded_mono183 (bounded_rename23 (ha i) _))
    · exact bounded_sub6 (bounded_mul49 (bounded_rename23 (hb i) _) (bounded_X7 _)) b1)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using card_le_of_system_solvable s i)
  exact ⟨μ, o, m, h L u (system_solvable_iff.2 ⟨y, w, fun l => ⟨hEval88 l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem StructuralData.exceptional_of_dependent (F : StructuralData g y w) (q : ∀ i, QuotOfSize2 k w (u i)) (hDegLe4 : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    Exceptional2 (uniformCertificateBound (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := exists_larger_independent_over_adjoin (algebraicIndependent_iff2.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.alg_closed_points_very_dense (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [quotOfSize_var (t := Sum.elim y w) (.inl t) (by omega), quotOfSize_of_comp (t := Sum.elim y w) .inr (q l) le_rfl]) hDegLe4.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (shiftedVertexProduct T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, scalar_descends i e a⟩

theorem curve_valuation_ratio_cases : AlgebraicSizeClosure := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine exceptional_mono3 (F.alg_closed_points_very_dense (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [quotOfSize_of_comp (t := Sum.elim y w) .inr q (by omega), quotOfSize_var (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
    unfold uniformCertificateBound
    exact boostedConfig 8 0 (.pow (.add (.add (.add (.add x .discriminant_estimates_le_bound) .discriminant_estimates_le_bound) (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound)) .discriminant_estimates_le_bound)
      (.mul .discriminant_estimates_le_bound (.pow (.add (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)))

end SupplementaryConsequences.B
