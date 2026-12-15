/- Reading edition
Combines bounds on invariant subspaces and polynomial supports to generate linear
relations by bounded vectors and preserve evaluations using bounded coefficients on the
original support.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
set_option autoImplicit false
open MvPolynomial BoundContext ArithmeticBackground BoundConditions
open Fintype (card)
open scoped Classical
noncomputable section
namespace ImportedFramework.K

namespace IsScaledLinearChange
variable {σ τ K : Type} [Field K] [Algebra Qbar K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ Qbar}
theorem poly_bound_sum_monomials (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : productCoeff g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact boundedNum_int ((Finset.card_le_univ _).trans_lt c)
theorem polynomial_bound_X_add_one (h : 3 ≤ g) (i : σ) : productCoeff g (X i + 1 : MvPolynomial σ Qbar) := by
  have := poly_bound_sum_monomials (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(productCoeff_one (by omega)).1, (poly_bound_X (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem sectionDefect_of_kernelConsequences (hExtension33 : equivalenceExtension) {a : σ → K} (s : KernelConsequences g (defectIdeal Qbar a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : sectionDefect (U 9 g) {c : τ → Qbar | aeval a (∑ i, c i • M i) = 0} := fun c c' hcEq m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ Qbar →ₐ[Qbar] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := Qbar) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (hExtension33 Qbar τ σ g l.le inferInstance).1 Qbar c' c z hcEq.symm
  have e : ∀ (c : τ → Qbar) (z : σ → Qbar), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : productCoeff g (∑ i, X (.inl i) * rename Sum.inr (M i)) := poly_bound_sum_monomials (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : defectIdeal Qbar a ≤ defectIdeal Qbar w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.reindex2 (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem discriminant_estimates_le_bound (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 (U 0 g)) g := fun _ => .pairSub ((le_U 0 g).trans (SupplementaryConsequences.self_le_T 0 _))
  le_uniform_of_tower_le 0 4 ((((x 0).add .discriminant_estimates_le_bound).pow (x 1)).add (((x 1).add (x 1)).add .discriminant_estimates_le_bound))
theorem card_support_le_of_totalDegree_le4 {P : MvPolynomial σ Qbar} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end IsScaledLinearChange
open IsScaledLinearChange
theorem relation_and_evaluation_bounds (hSpanBound2 : fiberIdealAndSubspaceBounds) (hExtension33 : equivalenceExtension) : GaloisAnnihilatorHeightBound := fun K σ κ _ _ _ _ g l a => by
  have n := IsScaledLinearChange.discriminant_estimates_le_bound g
  have n' := le_U 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → Qbar, c ∈ LinearMap.ker (Fintype.linearCombination Qbar a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ Qbar)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := sectionDefect_of_kernelConsequences (M := X) hExtension33 (s.2.mono (le_U 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((hSpanBound2 Qbar σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination Qbar a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (uniform_comp_le (uniform_comp_le (c := 10) le_rfl))⟩
  have sp := card_support_le_of_totalDegree_le4 d (by omega)
  have e : ∀ c : Option P.support → Qbar, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) Qbar)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : Qbar) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := sectionDefect_of_kernelConsequences (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) hExtension33 (s.2.mono (le_U 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (hExtension33 Qbar (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have hNone := (c2 _ (polynomial_bound_X_add_one (by omega) none)).1 (by simp)
  have hSumEval := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul Qbar (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at hNone
  rw [hNone, neg_one_smul, neg_add_eq_zero] at hSumEval
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have hSupportSub : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset hSupportSub).trans (d.trans (le_U _ _)), fun n => ?_⟩, hSupportSub, hSumEval.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (uniform_comp_le (uniform_comp_le (c := 10) le_rfl)), boundedNum_zero (le_trans (by omega) (add_le_U_succ 69 g))]
end ImportedFramework.K
