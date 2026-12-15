/- Reading edition
Derives from abstract finite-rank trace axioms that finite rank is preserved by
composition, sums and differences, and that the trace is additive and satisfies the cyclic
identity tr(uv) = tr(vu).
-/

import P.Arithmetic.A.AbstractTraceIdentityStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace FiniteRankTrace

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem finiteRank_comp_of_inner (hf : FiniteRankTraceAxioms) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : IsFiniteRank2 E) : IsFiniteRank2 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem finiteRank_comp_of_outer (hf : FiniteRankTraceAxioms) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : IsFiniteRank2 E') : IsFiniteRank2 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem finiteRank_add (hf : FiniteRankTraceAxioms) {E E' : X →ₗ[k] Y} (h : IsFiniteRank2 E) (h' : IsFiniteRank2 E') : IsFiniteRank2 (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem finiteRank_sub (hf : FiniteRankTraceAxioms) {E E' : X →ₗ[k] Y} (h : IsFiniteRank2 E) (h' : IsFiniteRank2 E') : IsFiniteRank2 (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem trace_add3 (hf : FiniteRankTraceAxioms) {E E' : End k X} (h : IsFiniteRank2 E) (h' : IsFiniteRank2 E') :
    finiteTrace (E + E') = finiteTrace E + finiteTrace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem trace_sub3 (hf : FiniteRankTraceAxioms) {E E' : End k X} (h : IsFiniteRank2 E) (h' : IsFiniteRank2 E') :
    finiteTrace (E - E') = finiteTrace E - finiteTrace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem trace_comp_comm2 (hf : FiniteRankTraceAxioms) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : IsFiniteRank2 u) :
    finiteTrace (u ∘ₗ v) = finiteTrace (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end FiniteRankTrace

open FiniteRankTrace in
theorem finite_rank_trace_consequence : TateTraceStep := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, hSection⟩ := hps
  have transfer_compatible_of_group_action : ∀ (T : End k A) (U : End k V), IsFiniteRank2 (p ∘ₗ T - U ∘ₗ p) → IsFiniteRank2 (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact finiteRank_sub hf (finiteRank_comp_of_outer hf s h) (finiteRank_comp_of_inner hf U hSection)
  have key : ∀ (T T' : End k A) (U U' : End k V), IsFiniteRank2 (p ∘ₗ T - U ∘ₗ p) → IsFiniteRank2 (p ∘ₗ T' - U' ∘ₗ p) →
      IsFiniteRank2 (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      tateTrace p s (T * T') (U * U') = finiteTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        finiteTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        finiteTrace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        finiteTrace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + finiteTrace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        finiteTrace (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := transfer_compatible_of_group_action T U h
    have hSecond20 := transfer_compatible_of_group_action T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := finiteRank_comp_of_outer hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := finiteRank_comp_of_outer hf U' hE
    have h3 := finiteRank_comp_of_inner hf U hSecond20
    have h4 := finiteRank_comp_of_outer hf (T' ∘ₗ s) he
    have h5 := finiteRank_comp_of_inner hf (p ∘ₗ T) h4
    refine ⟨eq ▸ finiteRank_add hf (finiteRank_add hf (finiteRank_add hf h1 h2) h3) h5, ?_⟩
    have hLeftComp : finiteTrace ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        finiteTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        finiteTrace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← trace_comp_comm2 hf _ _ h4]
      have hRightComp : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [hRightComp, trace_sub3 hf (finiteRank_comp_of_outer hf (T' ∘ₗ T) he)
        (finiteRank_comp_of_inner hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (finiteRank_comp_of_outer hf T he))]
    show finiteTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + finiteTrace (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, trace_add3 hf (finiteRank_add hf (finiteRank_add hf h1 h2) h3) h5, trace_add3 hf (finiteRank_add hf h1 h2) h3,
      trace_add3 hf h1 h2, hLeftComp]
    ring
  obtain ⟨hKeyForward, r1⟩ := key T T' U U' hT hT'
  obtain ⟨hKeyBackward, r2⟩ := key T' T U' U hT' hT
  have hE := transfer_compatible_of_group_action T U hT
  have hSecond20 := transfer_compatible_of_group_action T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : tateTrace p s (T * T' - T' * T) (U * U' - U' * U) =
        tateTrace p s (T * T') (U * U') - tateTrace p s (T' * T) (U' * U) := by
      unfold tateTrace
      have hCompDistrib : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have hDiffSplit : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [hCompDistrib, hDiffSplit, trace_sub3 hf (finiteRank_comp_of_outer hf _ he) (finiteRank_comp_of_outer hf _ he), trace_sub3 hf hKeyForward hKeyBackward]
      ring
    have s1 := trace_comp_comm2 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (finiteRank_comp_of_outer hf T he)
    have s2 := trace_comp_comm2 hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) hSecond20
    have hTraceComm := trace_comp_comm2 hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have hTraceCommSymm := trace_comp_comm2 hf (p ∘ₗ T' ∘ₗ s - U') U hSecond20
    rw [lsub, r1, r2, s1, s2, ← hTraceComm, hTraceCommSymm]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact finiteRank_sub hf (finiteRank_add hf (finiteRank_comp_of_outer hf T' hT) (finiteRank_comp_of_inner hf U hT'))
      (finiteRank_add hf (finiteRank_comp_of_outer hf T hT') (finiteRank_comp_of_inner hf U' hT))
  · unfold tateTrace
    have hCompDistrib : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have hDiffSplit : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [hCompDistrib, hDiffSplit, trace_add3 hf (finiteRank_comp_of_outer hf _ he) (finiteRank_comp_of_outer hf _ he), trace_add3 hf hE hSecond20]
    ring
  · intro point h
    unfold tateTrace
    have q : p ∘ₗ T ∘ₗ s - point = (p ∘ₗ T ∘ₗ s - U) + (U - point) := by abel
    rw [q, trace_add3 hf hE h]
    ring

end ArithmeticCore.ValuedFunctionFields.Conjugation
