/- Reading edition
Proves the stabilized ℓ-adic decomposition cost is a subadditive limit, gives eventual and
uniform decomposition bounds below it, and bounds the cost of a finite sum by the maximum
plus G log count.
-/

module

public import P.Auxiliary.P.PadicDecompositionCostBoundsPart2
import P.Auxiliary.L.LagrangeBasisAtIntegerNodes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (hGPos3 : 0 < G)
include hGPos3

set_option linter.unusedSectionVars false

private theorem bddBelow_ratio (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = padicDecompositionCost F ℓ G (scale2 n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (of_infVal_lt hGPos3 (tensorPow_ne_zero h0 n) hr).neg_padicValRat_le hGPos3 (x := fun v _ => x v)
    (by simpa [scale2] using pow_ne_zero n hx)
  simp [scale2, padicValRat.pow] at this
  linarith

private theorem tensor_pow_cost_subadditive (h0 : S ≠ 0) : Subadditive fun n => padicDecompositionCost F ℓ G (scale2 n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => of_infVal_lt hGPos3 (F := F) (ℓ := ℓ) (y := y) (tensorPow_ne_zero h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).tensor2 hGPos3 (h n)).of_intRestricts hGPos3 (tensorPow_add S m n).1).infVal_le hGPos3 (tensorPow_ne_zero h0 _)
  dsimp only
  linarith

private theorem tendsto_normalized_tensor_pow_cost (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => padicDecompositionCost F ℓ G (scale2 n S) y / n) atTop (𝓝 (valClosure F ℓ G S y)) := by
  have hs := tensor_pow_cost_subadditive hGPos3 (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := bddBelow_ratio hGPos3 (F := F) (ℓ := ℓ) (y := y) h0
  rw [show valClosure F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold valClosure; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem eventually_tensor_pow_decomposition (h0 : S ≠ 0) (h : valClosure F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, PadicDecompBound F ℓ G y (scale2 n S) (n * a) := by
  filter_upwards [(tendsto_normalized_tensor_pow_cost hGPos3 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hnNonneg
  rw [div_lt_iff₀ (by exact_mod_cast hnNonneg), mul_comm] at hn
  exact of_infVal_lt hGPos3 (tensorPow_ne_zero h0 n) hn

theorem exists_tensor_pow_decomposition (h0 : S ≠ 0) (h : valClosure F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ PadicDecompBound F ℓ G y (scale2 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_tensor_pow_decomposition hGPos3 h0 h)).exists

theorem PadicDecompBound.mul_asymptotic_cost_le {n : ℕ} (h : PadicDecompBound F ℓ G y (scale2 n S) r) (h0 : S ≠ 0) :
    n * valClosure F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [scale2] using h.neg_padicValRat_le hGPos3 (x := fun _ i => i.elim0) (by simp [scale2])
  · have h1 : valClosure F ℓ G S y ≤ padicDecompositionCost F ℓ G (scale2 n S) y / n := csInf_le (bddBelow_ratio hGPos3 h0) ⟨n, hn, rfl⟩
    have h2 := h.infVal_le hGPos3 (tensorPow_ne_zero h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem PadicDecompBound.asymptotic_cost_le {n : ℕ} (h : PadicDecompBound F ℓ G y (scale2 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    valClosure F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mul_asymptotic_cost_le hGPos3 h0) (by exact_mod_cast hn)

private theorem exists_uniform_additive_bound (h : ∀ᶠ n : ℕ in atTop, PadicDecompBound F ℓ G y (scale2 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, PadicDecompBound F ℓ G y (scale2 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => PadicDecompBound.exists_bound (F := F) (ℓ := ℓ) (G := G) (y := y) (scale2 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono hGPos3 (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono hGPos3 (by linarith [le_max_right K 0])

private theorem big_tensor_decomposition_of_pow {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), PadicDecompBound F ℓ G y (scale2 n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : PadicDecompBound F ℓ G y (bigTensor fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := PadicDecompBound.bigTensor hGPos3 fun i => h i (Fintype.card {k // u k = i})
  refine (hK.of_intRestricts hGPos3 (IntRestricts.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono hGPos3 ?_
  · simp only [bigTensor, scale2]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem asymptotic_cost_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → valClosure F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    valClosure F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, PadicDecompBound F ℓ G y (scale2 n (T i)) (n * (s + ε) + K) := fun i => by
    refine exists_uniform_additive_bound hGPos3 ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show scale2 n (T i) = 0 from funext fun z => by simp [scale2, hi, hn.ne']]
      exact PadicDecompBound.topPath _
    · exact eventually_tensor_pow_decomposition hGPos3 hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, PadicDecompBound F ℓ G y (scale2 n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show scale2 n (∑ i, T i) = ∑ u : Fin n → ι, bigTensor fun k => T (u k) from
      funext fun z => by simp [scale2, bigTensor, Fintype.prod_sum]]
    refine PadicDecompBound.sum2 (fun u => big_tensor_decomposition_of_pow hGPos3 hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ hGPos3.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact Interpolation2.le_of_linear_const_bound (c := ∑ i, K i) fun n => by linarith [(hw n).mul_asymptotic_cost_le hGPos3 h0]

end AuxiliaryTheory.PlanarValuation
