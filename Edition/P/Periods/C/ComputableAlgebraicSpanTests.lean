/- Reading edition
Characterizes span membership and orthogonal complements using finite list and matrix
witnesses, then proves computability of both tests over algebraic numbers.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

namespace PeriodLatticeRealization

open Matrix Submodule Computable2.tailComplementSum Computable2.ComputableAlg

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem mem_span_iff_dotProduct_vanishes {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem orthogonal_le_iff_exists_matrix [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨mem_span_iff_dotProduct_vanishes.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := mem_span_iff_dotProduct_vanishes.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open AbelianVarietyGalois

theorem listVector_ofFn {t : ℕ} (v : Fin t → AlgNumbers) : listCoordinate t (List.ofFn v) = v := funext fun i => by simp [listCoordinate]

theorem listVector_map_range {t : ℕ} (f : ℕ → AlgNumbers) : listCoordinate t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [listCoordinate]

theorem listVector_dotProduct_eq_sum (t : ℕ) (a b : List AlgNumbers) :
    listCoordinate t a ⬝ᵥ listCoordinate t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem forall_vector_iff_forall_list {t : ℕ} {p : (Fin t → AlgNumbers) → Prop} : (∀ v, p v) ↔ ∀ v, p (listCoordinate t v) :=
  ⟨fun h _ => h _, fun h v => listVector_ofFn v ▸ h _⟩

theorem mem_span_iff_list_combination {t : ℕ} {w : List AlgNumbers} {R : List (List AlgNumbers)} :
    listCoordinate t w ∈ span AlgNumbers (listCoordinate t '' {r | r ∈ R}) ↔ ∃ c : List (AlgNumbers × List AlgNumbers), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs hNegS using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← hNegS, listCoordinate, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • listCoordinate t x.2) (List.forall_mem_map.2 fun x hx =>
      (span AlgNumbers (listCoordinate t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [listCoordinate, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem orthogonal_eq_span_iff_list_matrix {t : ℕ} {R S : List (List AlgNumbers)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ listCoordinate t r = 0) ↔ v ∈ span AlgNumbers (listCoordinate t '' {r | r ∈ S})) ↔ ∃ P : List (List AlgNumbers),
      (∀ i ∈ List.range t, listCoordinate t (P.getD i []) ∈ span AlgNumbers (listCoordinate t '' {r | r ∈ R}) ∧
        listCoordinate t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span AlgNumbers (listCoordinate t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, listCoordinate t r ⬝ᵥ listCoordinate t s = 0 := by
  have k := orthogonal_le_iff_exists_matrix (R := listCoordinate t '' {r | r ∈ R}) (W := span AlgNumbers (listCoordinate t '' {r | r ∈ S}))
  simp only [listVector_map_range, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => listCoordinate t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (mem_span_iff_dotProduct_vanishes.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, listVector_ofFn] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable AlgNumbers] [ComputableArith]

theorem computablePred_list_mem_span : ComputablePred fun x : ℕ × List AlgNumbers × List (List AlgNumbers) =>
    listCoordinate x.1 x.2.1 ∈ span AlgNumbers (listCoordinate x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List AlgNumbers × List (List AlgNumbers)) × List (AlgNumbers × List AlgNumbers) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by show_map_computable
  have no : ComputablePred fun y : (ℕ × List AlgNumbers × List (List AlgNumbers)) × List AlgNumbers => ¬ ((∀ r ∈ y.1.2.2,
      listCoordinate y.1.1 y.2 ⬝ᵥ listCoordinate y.1.1 r = 0) → listCoordinate y.1.1 y.2 ⬝ᵥ listCoordinate y.1.1 y.1.2.1 = 0) := by
    simp only [listVector_dotProduct_eq_sum]
    show_map_computable
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(rePred_exists_of_computablePred yes).of_eq fun x => (mem_span_iff_list_combination (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (rePred_exists_of_computablePred no).of_eq fun x => ?_⟩
  rw [mem_span_iff_dotProduct_vanishes, forall_vector_iff_forall_list, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem computablePred_mem_span_comp {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List AlgNumbers} {R : A → List (List AlgNumbers)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => listCoordinate (t a) (w a) ∈ span AlgNumbers (listCoordinate (t a) '' {r | r ∈ R a}) :=
  (pred_comp computablePred_list_mem_span (ht.pair (hw.pair hR)) :)

theorem computablePred_orthogonal_eq_span : ComputablePred fun x : ℕ × List (List AlgNumbers) × List (List AlgNumbers) => ∀ v : Fin x.1 → AlgNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ listCoordinate x.1 r = 0) ↔ v ∈ span AlgNumbers (listCoordinate x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List AlgNumbers) × List (List AlgNumbers)) × List (List AlgNumbers) =>
      (∀ i ∈ List.range y.1.1, listCoordinate y.1.1 (y.2.getD i []) ∈ span AlgNumbers (listCoordinate y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        listCoordinate y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span AlgNumbers (listCoordinate y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, listCoordinate y.1.1 r ⬝ᵥ listCoordinate y.1.1 s = 0 := by
    refine pred_and (pred_forall_mem_list ?_ (by fun_prop)) (by simp only [listVector_dotProduct_eq_sum]; show_map_computable)
    refine pred_and (computablePred_mem_span_comp (by fun_prop) (by fun_prop) (by fun_prop))
      (computablePred_mem_span_comp (by fun_prop) ?_ (by fun_prop))
    refine Computable2.tailComplementSum.map (by fun_prop) ?_
    exact computable_sub6 (Computable2.tailComplementSum.ite_guard (by show_map_computable) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List AlgNumbers) × List (List AlgNumbers)) × List AlgNumbers => ¬ ((∀ r ∈ y.1.2.1,
      listCoordinate y.1.1 y.2 ⬝ᵥ listCoordinate y.1.1 r = 0) ↔ listCoordinate y.1.1 y.2 ∈ span AlgNumbers (listCoordinate y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (computablePred_iff (by simp only [listVector_dotProduct_eq_sum]; show_map_computable) (computablePred_mem_span_comp (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(rePred_exists_of_computablePred yes).of_eq fun x =>
    (orthogonal_eq_span_iff_list_matrix (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (rePred_exists_of_computablePred no).of_eq fun x => by rw [forall_vector_iff_forall_list, not_forall]⟩

end PeriodLatticeRealization
