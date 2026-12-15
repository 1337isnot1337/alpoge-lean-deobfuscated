/- Reading edition
Proves monotonicity and base cases for flag weight bounds and uses induction on dimension
to obtain an explicit bound from the supplied step hypothesis.
-/

import P.UniformPoints.U.UniformFieldBoundStatements

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FlagWeightBounds.W
open Set UniformPoints2.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_mem_valuation_subring (O : ValuationSubring K) (o : BoundContext.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem valuation_eq_one_of_algebraic [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : BoundContext.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, integral_mem_valuation_subring O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, integral_mem_valuation_subring O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem algebraic_of_empty_basis {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.hasInst.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem one_le_height5 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ UniformBounds2.ht z O := by
  unfold UniformBounds2.ht
  exact le_max_left _ _

theorem coordinate_bound_mono {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : Db k z c x) (e : c ≤ c') :
    Db k z c' x := by
  unfold Db at h ⊢
  obtain ⟨φ, hPhiSpec, hφ⟩ := h
  exact ⟨φ, hPhiSpec, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (one_le_height5 z O) e
    | exact pow_le_pow_right_of_le_one' (one_le_height5 z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (one_le_height5 z O) e))⟩
end base

theorem flag_weights_mono {n s B B' : ℕ} (h : ApproximableBySmallSet n s B) (e : B ≤ B') : ApproximableBySmallSet n s B' := by
  unfold ApproximableBySmallSet UniformBounds2.ForAllFieldExtensions at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => coordinate_bound_mono (m ξ hξ) e, v⟩

theorem flag_weights_of_size_lt_dimension {n s B : ℕ} (e : s < n) : ApproximableBySmallSet n s B := by
  unfold ApproximableBySmallSet UniformBounds2.ForAllFieldExtensions
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem flag_weights_dimension_zero {s B : ℕ} (b : 1 ≤ B) : ApproximableBySmallSet 0 s B := by
  unfold ApproximableBySmallSet UniformBounds2.ForAllFieldExtensions
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, hBasis, -⟩ := d
  haveI := algebraic_of_empty_basis tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold Db
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : UniformBounds2.ht ![(1 : K)] O ≤ 1 := by
      unfold UniformBounds2.ht BoundContext.maxValuation2
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (one_le_height5 z O) B
    | exact one_le_pow' (one_le_height5 z O)
    | exact (pow_zero (UniformBounds2.ht z O)).symm.trans_le (pow_le_pow_right' (one_le_height5 z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact valuation_eq_one_of_algebraic O' o' fun h0 => hBasis (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem flag_weights_explicit_bound (approximation_of_height_criteria : ApproximationBoundSuccessor) : ∀ n s, ApproximableBySmallSet n s (ackIterate 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact flag_weights_dimension_zero (Control.discriminant_estimates_le_bound (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine flag_weights_mono (approximation_of_height_criteria n s _ (ih _)) ?_
    have hf : Control 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.succ_of_scale_by_q .pairSub) (.pow (.succ_of_scale_by_q .pairSub) .discriminant_estimates_le_bound)
    have hE : Control 6 (5 * n + 1 + 3) s (ackIterate 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := Control.map_mem2 le_rfl hf
    have hs := Control.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((Control.mul hs hs).mono (by omega))

end UniformPoints2.FlagWeightBounds.W
