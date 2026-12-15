import RationalAbc.ScoreCoordinates
import RationalAbc.ScoreBasis
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Maximizers in a finite affine chart

Choose the point at infinity of the new chart outside the image
of the finite field. Every original point then has a finite coordinate.
The key question is whether a better pair could appear over the
larger field. Mapping the two basis columns preserves their order
constraints and determinant. The score dichotomy still bounds every
competitor by the same gap, even those with new coefficients.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M78635.
-/

open Polynomial Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Charts
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

-- Project 11 · P.M78635 · lines 13–31
theorem targetEquation_map (l : OnePoint k) (x y : k[X]) : targetEquation (l.map φ) (x.map φ) (y.map φ) = (targetEquation l x y).map φ := by
  cases l <;> simp [targetEquation]

theorem pointOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) : pointOrder (b.map φ) D (q.map φ) = pointOrder b D q := by
  cases b
  · simp [pointOrder]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem meetsOrders_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : MeetsOrders n N b l D x y) :
    MeetsOrders n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v hv => ?_⟩
  simpa only [targetEquation_map, pointOrder_map, Polynomial.map_eq_zero] using h.2.2 v hv

theorem finiteModulus_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    finiteModulus n N (fun v => (b v).map φ) = (finiteModulus n N b).map φ := by
  rw [finiteModulus, finiteModulus, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

-- Project 11 · P.M78635 · lines 32–50
theorem score_le_of_extension {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : Maximizes (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    totalScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ score (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := exists_gap_basis n N id id (Set.injOn_id _)
  have up : totalScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have comparison := score_dichotomy (Option.map_injective φ.injective).injOn hG (meetsOrders_map φ s) (meetsOrders_map φ s')
      ((by simp [← hd] : _ = (finiteModulus n N id).map φ).trans (finiteModulus_map φ n N id).symm) h'
    by_cases same_ratio : f' * y.map φ = g' * x.map φ
    · exact (comparison.1 same_ratio).le
    · exact (comparison.2 same_ratio).trans (by omega)
  obtain ⟨f₀, g₀, best, nonneg⟩ := exists_nonnegative_maximizer (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ best.1
  have comparison := score_dichotomy (Set.injOn_id _) hG s s' hd h.1
  rw [← score] at comparison
  by_cases same_ratio : f * y = g * x
  · exact up.trans (comparison.1 same_ratio).ge
  · have := comparison.2 same_ratio
    omega

-- Project 11 · P.M78635 · lines 51–55
theorem totalScore_reindex (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    totalScore (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = totalScore a N b l f g := by
  rw [totalScore, totalScore, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
-- Project 11 · P.M78635 · lines 57–71
theorem exists_finite_chart [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

-- Project 11 · P.M78635 · lines 72–87
theorem exists_chart_maximizer {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : Maximizes (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      totalScore (fun v => 2 * n v) N b (fun v => v.map φ) F G = score (fun v => 2 * n v) N f g ∧
      (∀ s, projectiveMap F G (b s) = (projectiveMap f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        totalScore (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ score (fun v => 2 * n v) N f g := by
  obtain ⟨co, comparison, mapped_values⟩ := precompose_score γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨mapped_score, base_values⟩ := map_score φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [mapped_values, hb, base_values], fun F' G' h' => ?_⟩
  · simp only [comparison, hb]
    exact mapped_score
  · obtain ⟨coprime_back, back, -⟩ := precompose_score γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact score_le_of_extension φ h coprime_back

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Charts
