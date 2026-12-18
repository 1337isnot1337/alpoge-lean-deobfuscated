/- Reading edition
Defines bounded multiplicity decompositions of line tensors and combines them with grid
routing and counting estimates to prove asymptotic restriction of a pushed line tensor
into distance tensor powers.
-/

module

public import P.Auxiliary.G.GridRoutingDistanceTensorRestrictionPart2
public import P.Auxiliary.F.FourPointViolationDiagonalApprox
import P.Auxiliary.G.GridExpansionNumericalEstimatesPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion.GridRestriction
open TensorWordExpansion

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlane} {hm : Compatibility κ → Λ}
  {L : Fin 3 → (CellSide → Fin (2 ^ u)) → ℚ} {H : ℝ}

def HasBoundedMultiplicityDecomposition (u J : ℕ) (L : Fin 3 → (CellSide → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (CellSide → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      fixedMultiplicityTensor L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        HeightRestricts (H ^ k) (R P) (edgeDiagonal pairedCellSide fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem profileTerm_eq_sum [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hRouting3 : HasGridRouting pos hm h)
    (hu : 300 ≤ u) (hJNonneg : 0 < J) (hIndexJ : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : HasBoundedMultiplicityDecomposition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → CountingAndHeightBounds (κ * h) k}
    (hτ : τ ∈ admissibleMultiplicityFamilies (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (ImportedHeightTransferSite (κ * h) → Fin (u * k + 1)) → (Compatibility (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      glue2 L (τ 0) = ∑ P, R P ∧
      ∀ P, HeightRestricts ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (R P)) (scale2 n (scale2 β (distanceTensor pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : ImportedHeightTransferSite (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => gridContraction2 fun s => R s (P s),
    (congrArg gridContraction2 (funext fun s => (hR s).1)).trans (gridContraction_sum _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (grid_contraction_height_restricts hpos hRouting3 _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).trans_intRestricts (tensorPow_mul _ n β).1
    have hX := sum_le_log_bound (g := κ * h) hu hJNonneg hIndexJ hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := grid_load_cost_le (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have hCardLe : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hCardLe hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(gridContraction2 (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_gridContraction_le _ x
      _ ≤ ∏ _s : ImportedHeightTransferSite (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem grid_bounded_expansion [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hRouting3 : HasGridRouting pos hm h) (hu : 300 ≤ u) (hJNonneg : 0 < J) (hIndexJ : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : HasBoundedMultiplicityDecomposition u J L H) {e b : ℝ}
    (hL : Split2 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    BoundedExpansion θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (scale2 n (push hm (line_estimates κ (Fin (2 ^ u))))) (scale2 n (scale2 β (distanceTensor pos u))) := by
  obtain ⟨r, hr⟩ :=
    exists_tensorPow_grid_refinement (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, hZSpec⟩ :=
    exists_tensor_power_approximation L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : admissibleMultiplicityFamilies (κ * h) k 1 _ _ =>
    profileTerm_eq_sum hpos hh hRouting3 hu hJNonneg hIndexJ hH hβ hk hE τ.2
  refine ⟨_ × (ImportedHeightTransferSite (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (coarsenBoundary e)) j (coarsenBoundary e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (coarsenBoundary e)) j (coarsenBoundary e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (IntRestricts.sub' (fun _ (w : Fin n → Compatibility κ → Fin (2 ^ u)) e => r e (fun j => w j (coarsenBoundary e)) 0)
      fun _ => rfl).trans_height_restriction ((hR i.1).2 i.2).1
  · have h1 := hZSpec fun e => r e fun j => x (hm (coarsenBoundary e)) j (coarsenBoundary e)
    rw [one_mul, ← sum_coe_sort (s := admissibleMultiplicityFamilies (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (scale2 n (push hm (line_estimates κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [bigTensor, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem grid_asymp_restricts_cubic [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (hRouting3 : ∀ h, 0 < h → HasGridRouting pos hm h) (hu : 300 ≤ u) (hJNonneg : 0 < J)
    (hIndexJ : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hOneLeH : 1 ≤ H) (hH : HasBoundedMultiplicityDecomposition u J L H) (hL : Split2 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    AsympRestricts cubicGrowth (push hm (line_estimates κ (Fin (2 ^ u)))) (scale2 β (distanceTensor pos u)) := by
  refine AsympRestricts.of_double_exp_approx (integral_weighted_edge_tensor.scale2 β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := eventually_scaled_log_le_linear (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := eventually_quadratic_le_exp (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, hMGe200, hCardLeM, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have hCLeCube : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hMLeN : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have hCLe7 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right hMGe200 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have hCLeCeil : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have hCeilLt : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at hCLeCeil hCeilLt
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have hHundredHLe : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have hNLeMul : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have hMulLeAdd : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have hDivSuccLe : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at hNLeMul hMulLeAdd hDivSuccLe
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast hCardLeM.trans hMLeN
  refine (grid_bounded_expansion hpos hh (hRouting3 h hh) hu hJNonneg hIndexJ hH hL hβ hNLeMul (by omega) hE θ).mono ?_ ?_ ?_
  · refine truncation_error_le_exp_neg (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast hNLeMul) hCLeCeil (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (extended_state_factor_count_le (by omega) (by omega) hDivSuccLe).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg hOneLeH)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans hMLeN))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end AuxiliaryTheory.ProductExpansion.GridRestriction
