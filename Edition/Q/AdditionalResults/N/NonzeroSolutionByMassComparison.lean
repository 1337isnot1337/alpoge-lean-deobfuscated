/- Reading edition
For a matrix over a field, let row weight ≤ column weight on its support. If column mass
exceeds row mass at 0 < x < 1, there is a nonzero finitely supported kernel vector.
-/

module
public import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace sourceSiegel

lemma tsum_geometric_tail (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma tsum_pow_mul_count_le {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← tsum_geometric_tail x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end sourceSiegel

theorem exists_nonzero_solution_of_mass_lt {A C k : Type*} [Field k] (σ : A → ℕ) (rowWeight : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ rowWeight c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → rowWeight c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set sigmaCount : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with hSigmaCountDef
  set rowCount : ℕ → ℝ≥0∞ := fun s => ∑' c, if rowWeight c ≤ s then (1:ℝ≥0∞) else 0 with hLevelCountDef
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hInvSubNeTop : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * rowCount s < ∑' s, x ^ s * sigmaCount s := by
    simp only [hSigmaCountDef, hLevelCountDef]
    rw [sourceSiegel.tsum_pow_mul_count_le, sourceSiegel.tsum_pow_mul_count_le]; exact ENNReal.mul_lt_mul_right h1x hInvSubNeTop h
  obtain ⟨s, hs⟩ : ∃ s, rowCount s < sigmaCount s := by
    by_contra hSigmaLeLevel; push Not at hSigmaLeLevel
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hSigmaLeLevel s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if rowWeight c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set levelSet := hfin.toFinset with hLevelSetDef
  have hCs : ∀ c, c ∈ levelSet ↔ rowWeight c ≤ s := by
    intro c; simp only [hLevelSetDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have hCard5 : rowCount s = levelSet.card := by
    simp only [hLevelCountDef]
    rw [tsum_eq_sum (s := levelSet)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [hCard5] at hs
  simp only [hSigmaCountDef] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : levelSet.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (levelSet → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have hKerNeBot := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, hVMemKer, hVNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply hVNeZero
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ levelSet
    · have := congrFun (LinearMap.mem_ker.1 hVMemKer) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra hNonzero
        exact hc ((hCs c).2 ((hM c a.1 hNonzero).trans ha))
      simp [this]

end WittAuxiliary
