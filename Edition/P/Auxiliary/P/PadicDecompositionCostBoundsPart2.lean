/- Reading edition
Defines a bound saying a tensor splits into finitely many pieces with ℓ-adic norm bounds
whose exponential cost sums below exp(r/G), and proves monotonicity, sums, scaling, tensor
product, power and infimum-cost comparisons.
-/

module

public import P.Auxiliary.P.PadicTensorNormBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def PadicDecompBound (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, PadicTensorBound ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem tensor_sum_left {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensor2 (∑ j, t j) T = ∑ j, tensor2 (t j) T := by
  funext z; simp [tensor2, sum_mul]

namespace PadicDecompBound

theorem of_fintype_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, PadicTensorBound ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    PadicDecompBound F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem topPath (r : ℝ) : PadicDecompBound F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem of_single {m : ℤ} (h : PadicTensorBound ℓ m S) : PadicDecompBound F ℓ G y S (F.val (mkLabeled S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem exists_bound (S : (∀ v, X v) → ℚ) : ∃ r, PadicDecompBound F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_padic_bound (ℓ := ℓ) S
  exact ⟨_, of_single hm⟩

theorem sum2 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, PadicDecompBound F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : PadicDecompBound F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact of_fintype_sum _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (hGPos3 : 0 < G)
include hGPos3

theorem mono (h : PadicDecompBound F ℓ G y S r) (hr : r ≤ s) : PadicDecompBound F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hGPos3.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, PadicTensorBound ℓ m t → PadicTensorBound ℓ (m + k) (L t))
    (hc : ∀ t, F.val (mkLabeled (L t) y) ≤ F.val (mkLabeled t y) + c) (h : PadicDecompBound F ℓ G y T r) :
    PadicDecompBound F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) hGPos3.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem of_intRestricts (h : IntRestricts S T) (hT : PadicDecompBound F ℓ G y T r) : PadicDecompBound F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map hGPos3 (localApply fun v a b => (A v a b : ℚ)) (fun J t => localApply_sum _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.localApply A)
    fun t => by rw [add_zero]; exact F.upper_companion (IntRestricts.upper_companion ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : PadicDecompBound F ℓ G y S r) : PadicDecompBound F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact topPath _
  have := h.map hGPos3 (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem tensor2 (hS : PadicDecompBound F ℓ G y S r) (hT : PadicDecompBound F ℓ G y T s) :
    PadicDecompBound F ℓ G y (tensor2 S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [tensor_sum_left]
  refine PadicDecompBound.sum2 (fun j => hT.map hGPos3 (tensor2 (t j))
    (fun _ u => funext fun z => by simp [tensor2, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (mkLabeled (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).tensor2 h)
    fun u => (F.val_prod_le_add _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem of_eq_one (h : ∀ x, S x = 1) : PadicDecompBound F ℓ G y S 0 := by
  have h1 := of_single (F := F) (ℓ := ℓ) (G := G) (y := y)
    (PadicTensorBound.of_integral2 (fun _ => ⟨1, by simp [scale2]⟩ : Integral (scale2 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.of_intRestricts hGPos3 (IntRestricts.sub' (fun _ a _ => a) fun x => by simp [scale2, h x])

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, PadicDecompBound F ℓ G y (T i) (r i)) :
    PadicDecompBound F ℓ G y (bigTensor T) (∑ i, r i) := by
  have key (s : Finset ι) :
      PadicDecompBound F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact of_eq_one hGPos3 fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).tensor2 hGPos3 ih).of_intRestricts hGPos3 (IntRestricts.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem scale2 (h : PadicDecompBound F ℓ G y S r) (n : ℕ) : PadicDecompBound F ℓ G y (scale2 n S) (n * r) := by
  have := PadicDecompBound.bigTensor hGPos3 (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem neg_padicValRat_le (h : PadicDecompBound F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := exists_bound_le_val_sum ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (mkLabeled (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hGPos3] at h1
  have h2 := F.nonneg2 (mkLabeled (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end PadicDecompBound

section PositiveG
variable (hGPos3 : 0 < G)
include hGPos3

private theorem of_log_sum_exp {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, PadicTensorBound ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    PadicDecompBound F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hGPos3.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem PadicDecompBound.infVal_le (h : PadicDecompBound F ℓ G y S r) (h0 : S ≠ 0) : padicDecompositionCost F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (mkLabeled (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (of_log_sum_exp hGPos3 (fun j => (ht' j).2) h0).neg_padicValRat_le hGPos3 hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ hGPos3, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (mkLabeled (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem of_infVal_lt (h0 : S ≠ 0) (h : padicDecompositionCost F ℓ G S y < r) : PadicDecompBound F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_padic_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (of_log_sum_exp hGPos3 (fun j => (ht j).2) h0).mono hGPos3 ha.le

end PositiveG
end AuxiliaryTheory.PlanarValuation
