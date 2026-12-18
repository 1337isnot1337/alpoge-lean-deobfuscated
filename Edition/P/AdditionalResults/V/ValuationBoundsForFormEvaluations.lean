/- Reading edition
Bounds valuations of degree-d form evaluations by powers of the maximal coordinate
valuation, and shows invertible changes of basis preserve linear independence and spans
when building normalized coordinates.
-/

import P.AdditionalResults.D.DegreeFormsAndEndomorphismEquationSystem
import P.AdditionalResults.P.ProjectiveDescentAndValuationBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ValuationHeights3.EndomorphismEquations
open MvPolynomial Submodule Sum DerivationHeights.Compatibility
noncomputable section
variable {Q L ι α β : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {d δ t : ℕ} {x : ι → L} {ψ : α → L} {χ : β → L} {a₀ : α}
theorem valuation_le_of_mul_mem (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (h0 : ψ a₀ ≠ 0) {u : L} (h : ∀ a, u * ψ a ∈ prob Q x ψ) :
    O.valuation u ≤ maxValuation3 O x := by
  obtain ⟨m, m0, e⟩ := exists_coord_attaining_max_valuation O (Function.ne_iff.2 ⟨a₀, h0⟩)
  have := valuation_le_of_mem_span2 O hO (h m) (β := maxValuation3 O x * O.valuation (ψ m)) fun p => by
    rw [map_mul, ← e]; exact mul_le_mul' (valuation_le_max_valuation O x _) (valuation_le_max_valuation O ψ _)
  rw [map_mul] at this
  exact le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 m0))
theorem valuation_formEval_le (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (c : (Fin d → ι) → Q) (u : ι → L) :
    O.valuation (dyadicScale (algebraMap Q L ∘ c) u) ≤ maxValuation3 O u ^ d :=
  valuation_le_of_mem_span2 O hO ((span_pow_eq_span_prod u).le (mem_span_pow_iff2.2 ⟨c, rfl⟩)) fun ω => by
    rw [map_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun k _ => valuation_le_max_valuation O u _).trans_eq (by simp)
theorem segre_closed_of_polynomial_maps {B : Matrix β β Q} (h : B.det ≠ 0) (ind : LinearIndependent Q χ) : (LinearIndependent Q fun a => ∑ l, B a l • χ l) ∧
    span Q (Set.range fun a => ∑ l, B a l • χ l) = span Q (Set.range χ) :=
  ⟨Fintype.linearIndependent_iff.2 fun g z => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h
    (_root_.funext (Fintype.linearIndependent_iff.1 ind _ ((sum_smul_sum_smul2 g B χ).symm.trans z)))),
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (mem_span_range_iff_exists_fun Q).2 ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact coord_mem_span_of_invertible_matrix h χ a))⟩

theorem exists_invertible_transform_endomorphism_eq [IsAlgClosed Q] [Nonempty ι] (φ : L →ₐ[Q] L) (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ)
    (hm : span Q (Set.range χ) = prob Q x ψ) {f : ι → (Fin δ → ι) → Q} (hF : ∀ i, dyadicScale (algebraMap Q L ∘ f i) x = φ (x i))
    (hMax2 : ∀ V : Submodule Q L, (∀ a ∈ V, ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → O.valuation a ≤ maxValuation3 O x) →
      V.map φ.toLinearMap ≤ V ^ δ → V ≤ span Q (Set.range x))
    {y : UniformResiduesBelowDepth ι α β δ t → Q} (e0 : ∀ k, inverseEquations a₀ y k = 0) (e : ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0) :
    ∃ (g : Matrix ι ι Q) (c : Q) (u : ι → L), g.det ≠ 0 ∧ c ≠ 0 ∧ ∀ i, ∑ j, g i j • x j = u i ∧
      φ (u i) = algebraMap Q L c * singleScale (algebraMap Q L ∘ y) u i ∧
      u i ^ (t + δ) = ∑ j, dyadicPairEntry (algebraMap Q L ∘ y) u i j * singleScale (algebraMap Q L ∘ y) u j := by
  have e' := fun k => equations_zero_of_smul a₀ _ (e k) 1 (ψ a₀)⁻¹ (φ (ψ a₀)⁻¹)
  have w : ∀ i, φ (upperUnit a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i) = upperUnit a₀ (algebraMap Q L ∘ y) (φ (ψ a₀)⁻¹ • φ ∘ χ) i := fun i => by
    rw [map_linearCombo2]; congr 1 <;> funext k <;> simp
  have h1 : ∀ i a, upperUnit a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i * ψ a = ∑ l, y (inl (i, a, l)) • χ l := fun i a => by
    have := sub_eq_zero.1 (e (inl (i, a)))
    rw [linearCombo_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (ψ a), this, inv_mul_cancel_left₀ h0]
    exact Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have hEqPair := fun i j => sub_eq_zero.1 (e' (inr (inl (i, j))))
  have hEqSingle := fun i => sub_eq_zero.1 (e' (inr (inr i)))
  simp only [← w] at hEqPair
  clear e' w e
  generalize upperUnit a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) = u at h1 hEqPair hEqSingle
  have h2 : ∀ i a, u i * ψ a ∈ prob Q x ψ := fun i a => hm.le ((mem_span_range_iff_exists_fun Q).2 ⟨_, (h1 i a).symm⟩)
  have h3 : prob Q x ψ ≤ prob Q u ψ := hm.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    refine (mem_span_range_iff_exists_fun Q).2 ⟨fun p => y (inr (inl (l, p))), ?_⟩
    simp only [h1, sum_smul_sum_smul2, fun l' => sub_eq_zero.1 (e0 (inl (l, l')))]
    simp))
  have h4 : ∀ v : ι → Q, ∑ i, v i • u i = 0 → v = 0 := fun v z => _root_.funext fun j => by
    have a := Fintype.linearIndependent_iff.1 ind (fun l => ∑ i, v i * y (inl (i, a₀, l))) (by
      simp only [← sum_smul_sum_smul2, ← h1, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul])
    have b : ∑ l, y (inr (inr (inl (j, l)))) * ∑ i, v i * y (inl (i, a₀, l)) = v j := by
      simp only [Finset.mul_sum, mul_left_comm _ (v _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => sub_eq_zero.1 (e0 (inr (j, i)))]
      simp
    simpa [a] using b.symm
  have u0 : u ≠ 0 := fun z => one_ne_zero (h4 1 (by simp [z]))
  have hNe : singleScale (algebraMap Q L ∘ y) u ≠ 0 := fun z => u0 (_root_.funext fun i => eq_zero_of_pow_eq_zero ((hEqSingle i).trans (by simp [z])))
  obtain ⟨m, hm0⟩ := Function.ne_iff.1 hNe
  have hc : ∀ i, φ (u i) = φ (u m) / singleScale (algebraMap Q L ∘ y) u m * singleScale (algebraMap Q L ∘ y) u i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff hm0, mul_comm, hEqPair, mul_comm]
  obtain ⟨c, q⟩ := const (Q := Q) (r := φ (u m) / singleScale (algebraMap Q L ∘ y) u m) fun O hO => by
    obtain ⟨n, n0, en⟩ := exists_coord_attaining_max_valuation O hNe
    obtain ⟨s, s0, hs⟩ := exists_coord_attaining_max_valuation O u0
    have a1 : O.valuation (φ (u n)) ≤ maxValuation3 O (φ ∘ x) := valuation_le_of_mul_mem (ψ := φ ∘ ψ) O hO ((map_ne_zero φ).2 h0) fun a => by
      obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun Q).1 (h2 n a)
      exact (mem_span_range_iff_exists_fun Q).2 ⟨r, by simpa using congrArg φ hr⟩
    have a2 : maxValuation3 O (φ ∘ x) ≤ maxValuation3 O x ^ δ := Finset.sup_le fun i _ => (congrArg _ (hF i)).ge.trans (valuation_formEval_le O hO _ x)
    have a3 : maxValuation3 O x ≤ maxValuation3 O u := Finset.sup_le fun i _ => valuation_le_of_mul_mem O hO h0 fun a => h3 (subset_span ⟨(i, a), rfl⟩)
    have hPowLe : maxValuation3 O u ^ t * maxValuation3 O u ^ δ ≤ maxValuation3 O u ^ t * maxValuation3 O (singleScale (algebraMap Q L ∘ y) u) := by
      rw [← pow_add]
      refine (congrArg (· ^ (t + δ)) hs).trans_le (((map_pow _ _ _).symm.trans (congrArg _ (hEqSingle s))).trans_le
        (Valuation.map_sum_le _ fun j _ => (map_mul _ _ _).trans_le (mul_le_mul' ?_ (valuation_le_max_valuation O _ j))))
      exact valuation_formEval_le O hO (fun ω => y (inr (inr (inr (inr (s, j, ω)))))) u
    have hChain := a1.trans (a2.trans ((pow_le_pow_left' a3 δ).trans (le_of_mul_le_mul_left hPowLe (pow_pos (max_valuation_pos O u0) t))))
    rw [en, hc n, map_mul] at hChain
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 n0))).1 hChain)
  rw [← q] at hc
  have h5 := hMax2 (span Q (Set.range u)) (fun a z O hO => valuation_le_of_mem_span2 O hO z fun i => valuation_le_of_mul_mem O hO h0 (h2 i)) (by
    rw [map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine (congrArg (· ∈ span Q (Set.range u) ^ δ) ((hc i).trans (Algebra.smul_def _ _).symm)).mpr (smul_mem _ _ ?_)
    exact mem_span_pow_iff2.2 ⟨fun ω => y (inr (inr (inr (inl (i, ω))))), rfl⟩)
  choose g hg using fun i => (mem_span_range_iff_exists_fun Q).1 (h5 (subset_span ⟨i, rfl⟩))
  refine ⟨g, c, u, fun z => ?_, fun z => u0 (_root_.funext fun i => (map_eq_zero φ).1 ((hc i).trans (by simp [z]))),
    fun i => ⟨hg i, hc i, hEqSingle i⟩⟩
  obtain ⟨v, v0, hVecMul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
  have : ∀ j, ∑ i, v i * g i j = 0 := congrFun hVecMul
  exact v0 (h4 v (by simp only [← hg, sum_smul_sum_smul2, this, zero_smul, Finset.sum_const_zero]))

end
end ValuationHeights3.EndomorphismEquations
