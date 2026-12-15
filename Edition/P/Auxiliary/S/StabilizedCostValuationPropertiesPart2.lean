/- Reading edition
Proves that valuation closures and stabilized costs are monotone under integral
restriction and degeneration, subadditive for tensors, linear in tensor powers, shift
under prime scalars, and assembles a prime-local functional.
-/

module

public import P.Auxiliary.P.PadicDecompositionCostAndDiagonalsPart2
import P.Auxiliary.D.DiagonalEquivalenceClosurePart2
import P.Auxiliary.P.PadicDecompositionLiftingPart2
import P.Auxiliary.P.PolynomialCoefficientTensorsPart2
import P.Auxiliary.P.PolynomialWeightedDegenerationPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem DiagonalProductData.exists_equivalent_big_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → DiagonalProductData V) :
    ∃ w : DiagonalProductData V, Equivalent w.toTensor2 (bigTensor fun i => (z i).toTensor2) :=
  IsDiagonalEquiv.bigTensor fun i => IsDiagonalEquiv.toTensor2 (z i)

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (hGPos3 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hGPos3

set_option linter.unusedSectionVars false

theorem asymptotic_cost_le (hT : Integral T) (h0 : T ≠ 0) : valClosure F ℓ G T y ≤ F.val (mkLabeled T y) := by
  haveI := Fact.mk hℓ
  exact PadicDecompBound.asymptotic_cost_le hGPos3 (n := 1) (PadicDecompBound.mono hGPos3 (PadicDecompBound.of_intRestricts hGPos3 (tensorPow_one T).1
    (PadicDecompBound.of_single (PadicTensorBound.of_integral2 hT))) (by simp)) h0 one_pos

theorem asymptotic_valuation_mono (h : IntRestricts S T) (h0 : S ≠ 0) : valClosure F ℓ G S y ≤ valClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 (h.upper_companion.ne_zero_of_ne_zero h0) ha
  exact (hd.of_intRestricts hGPos3 (h.scale2 n)).asymptotic_cost_le hGPos3 h0 hn

theorem asymptotic_cost_tensor_le (hS : S ≠ 0) (hT : T ≠ 0) :
    valClosure F ℓ G (tensor2 S T) y ≤ valClosure F ℓ G S y + valClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_tensor_pow_decomposition hGPos3 hS (lt_add_of_pos_right (valClosure F ℓ G S y) h2)).and
    (eventually_tensor_pow_decomposition hGPos3 hT (lt_add_of_pos_right (valClosure F ℓ G T y) h2)))).exists
  have := (PadicDecompBound.of_intRestricts hGPos3 (tensorPow_tensor S T n).1 (hS'.tensor2 hGPos3 hT')).mono hGPos3 (mul_add _ _ _).symm.le
  linarith [this.asymptotic_cost_le hGPos3 (tensor_ne_zero hS hT) hn]

theorem asymptotic_cost_tensor_pow (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    valClosure F ℓ G (scale2 n T) y = n * valClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      exists_tensor_pow_decomposition hGPos3 h0 (lt_add_of_pos_right (valClosure F ℓ G T y) (div_pos hε hn'))
    have := PadicDecompBound.of_intRestricts hGPos3 (S := scale2 m (scale2 n T)) (T := scale2 n (scale2 m T))
      (IntRestricts.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.scale2 hGPos3 n)
    have := (this.mono hGPos3 (mul_left_comm _ _ _).le).asymptotic_cost_le hGPos3 (tensorPow_ne_zero h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := exists_tensor_pow_decomposition hGPos3 (tensorPow_ne_zero h0 n) ha
    have := (PadicDecompBound.of_intRestricts hGPos3 (tensorPow_mul T m n).1 hd).mul_asymptotic_cost_le hGPos3 h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem asymptotic_cost_smul_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    valClosure F ℓ G (c • T) y ≤ valClosure F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 h0 (lt_add_of_pos_right (valClosure F ℓ G T y) hε)
  have := (hd.smul hGPos3 (c ^ n)).mono hGPos3
    (s := n * (valClosure F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • scale2 n T = scale2 n (c • T) from funext fun _ => by
    simp [scale2, Finset.prod_mul_distrib]] at this
  linarith [this.asymptotic_cost_le hGPos3 (smul_ne_zero hc h0) hn]

theorem asymptotic_cost_smul (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    valClosure F ℓ G (c • T) y = valClosure F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (asymptotic_cost_smul_le hℓ hG hGPos3 h0 hc) ?_
  have := asymptotic_cost_smul_le hℓ hG hGPos3 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem asymptotic_cost_le_of_degeneration2 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IntDegeneratesWith A e S T)
    (h0 : S ≠ 0) :
    valClosure F ℓ G S y ≤ valClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_tensor_pow_decomposition hGPos3 (h.ne_zero_of_ne_zero h0) ha
  have := PadicDecompBound.asymptotic_cost_le_of_degeneration hG hGPos3 (h.scale2 n) (tensorPow_ne_zero h0 n) hd
  rw [asymptotic_cost_tensor_pow hℓ hG hGPos3 h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem eventually_exists_integral_approx (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, scale2 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (mkLabeled T y) - valClosure F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (mkLabeled U y) ≤ n * F.val (mkLabeled T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [eventually_tensor_pow_decomposition hGPos3 h0 (lt_add_of_pos_right (valClosure F ℓ G T y) hε)] with n hd η
  exact (hd.eventually_exists_integral_approx hG hGPos3 (hT.scale2 n) _).imp fun b ⟨U, hU, hc, hb, hWitnessBound⟩ =>
    ⟨U, hU, hc, hb, fun h => (hWitnessBound h).trans_eq (by ring)⟩

private theorem asymptotic_cost_tensor_aux_le (hS : S ≠ 0) (hT : T ≠ 0) (hU : IsDiagonalEquiv U) :
    valClosure F ℓ G (tensor2 S (tensor2 T U)) y ≤ valClosure F ℓ G (tensor2 S T) y + F.val (mkLabeled U y) := by
  linarith [asymptotic_valuation_mono hℓ hG hGPos3 (tensor_assoc2 S T U).2 (tensor_ne_zero hS (tensor_ne_zero hT hU.ne_zero_of_ne_zero)),
    asymptotic_cost_tensor_le hℓ hG hGPos3 (tensor_ne_zero hS hT) hU.ne_zero_of_ne_zero, asymptotic_cost_le hℓ hG hGPos3 hU.curve_coordinates_integral_over_x hU.ne_zero_of_ne_zero]

omit hℓ hG hGPos3 in
private theorem le_stabilized_cost {a : ℝ}
    (h : ∀ z : DiagonalProductData V, a ≤ valClosure F ℓ G (tensor2 T z.toTensor2) y - F.val (mkLabeled z.toTensor2 y)) :
    a ≤ diagonalStabilizedCost F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem exists_common_stabilizing_tensor {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → diagonalStabilizedCost F ℓ G (T i) y < s) :
    ∃ w : DiagonalProductData V, ∀ i, T i ≠ 0 →
      valClosure F ℓ G (tensor2 (T i) w.toTensor2) y - F.val (mkLabeled w.toTensor2 y) < s := by
  let d : ι → DiagonalProductData V → ℝ := fun i z => valClosure F ℓ G (tensor2 (T i) z.toTensor2) y - F.val (mkLabeled z.toTensor2 y)
  have hz : ∀ i, ∃ z : DiagonalProductData V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_stabilized_cost fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : DiagonalProductData V, Equivalent w.toTensor2 (tensor2 a.toTensor2 b.toTensor2) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [asymptotic_valuation_mono hℓ hG hGPos3 (IntRestricts.tensor2 (IntRestricts.refl2 (T i)) e.1) (tensor_ne_zero hi w.diagonal_product_ne_zero),
      asymptotic_cost_tensor_aux_le hℓ hG hGPos3 hi a.diagonal_product_ne_zero (IsDiagonalEquiv.toTensor2 b), F.upper_companion e.2.upper_companion y,
      F.mul _ _ y a.diagonal_product_ne_zero b.diagonal_product_ne_zero]
  let r : DiagonalProductData V → DiagonalProductData V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (DiagonalProductData V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (DiagonalProductData V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := IsDiagonalEquiv.tensor2 (IsDiagonalEquiv.toTensor2 a) (IsDiagonalEquiv.toTensor2 b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (tensor_comm _ _).1, (tensor_comm _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : ShiftChainCondition F ℓ G y)
include ht

theorem stabilized_cost_le_candidate (h0 : T ≠ 0) (z : DiagonalProductData V) :
    diagonalStabilizedCost F ℓ G T y ≤ valClosure F ℓ G (tensor2 T z.toTensor2) y - F.val (mkLabeled z.toTensor2 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := asymptotic_valuation_mono hℓ hG hGPos3 (S := T x • w.toTensor2) (T := tensor2 T w.toTensor2)
    (IntRestricts.sub' (fun v a => (x v, a)) fun _ => by simp [tensor2])
    (smul_ne_zero hx w.diagonal_product_ne_zero)
  rw [asymptotic_cost_smul hℓ hG hGPos3 w.diagonal_product_ne_zero hx] at this
  linarith [ht w]

private theorem stabilized_cost_le_aux_tensor (h0 : T ≠ 0) (hU : IsDiagonalEquiv U) :
    diagonalStabilizedCost F ℓ G T y ≤ valClosure F ℓ G (tensor2 T U) y - F.val (mkLabeled U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [asymptotic_valuation_mono hℓ hG hGPos3 (IntRestricts.tensor2 (IntRestricts.refl2 T) e.1) (tensor_ne_zero h0 w.diagonal_product_ne_zero),
    stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 w, F.congr e y]

theorem stabilized_cost_le_val (hT : Integral T) (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G T y ≤ F.val (mkLabeled T y) := by
  let z : DiagonalProductData V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z, F.mul T z.toTensor2 y h0 z.diagonal_product_ne_zero,
    asymptotic_cost_le hℓ hG hGPos3 (hT.tensor2 z.curve_coordinates_integral_over_x) (tensor_ne_zero h0 z.diagonal_product_ne_zero)]

theorem stabilized_cost_smul_prime (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G ((ℓ : ℚ) • T) y = diagonalStabilizedCost F ℓ G T y - 1 := by
  have hEllCastNeZero : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : DiagonalProductData V) :
      valClosure F ℓ G (tensor2 ((ℓ : ℚ) • T) z.toTensor2) y = valClosure F ℓ G (tensor2 T z.toTensor2) y - 1 := by
    rw [show tensor2 ((ℓ : ℚ) • T) z.toTensor2 = (ℓ : ℚ) • tensor2 T z.toTensor2 from
        funext fun _ => by simp [tensor2, mul_assoc],
      asymptotic_cost_smul hℓ hG hGPos3 (tensor_ne_zero h0 z.diagonal_product_ne_zero) hEllCastNeZero, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (le_stabilized_cost fun z => ?_)) (le_stabilized_cost fun z => ?_) <;>
    linarith [hk z, stabilized_cost_le_candidate hℓ hG hGPos3 ht (smul_ne_zero hEllCastNeZero h0) z, stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z]

theorem stabilized_cost_mono (h : IntRestricts S T) (h0 : S ≠ 0) : diagonalStabilizedCost F ℓ G S y ≤ diagonalStabilizedCost F ℓ G T y :=
  le_stabilized_cost fun z => by
    linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z,
      asymptotic_valuation_mono hℓ hG hGPos3 (IntRestricts.tensor2 h (IntRestricts.refl2 z.toTensor2)) (tensor_ne_zero h0 z.diagonal_product_ne_zero)]

theorem stabilized_cost_tensor_le (hS : S ≠ 0) (hT : T ≠ 0) :
    diagonalStabilizedCost F ℓ G (tensor2 S T) y ≤ diagonalStabilizedCost F ℓ G S y + diagonalStabilizedCost F ℓ G T y :=
  sub_le_iff_le_add.1 <| le_stabilized_cost fun z => sub_le_comm.1 <| le_stabilized_cost fun w => by
    linarith [stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht (tensor_ne_zero hS hT) ((IsDiagonalEquiv.toTensor2 z).tensor2 (IsDiagonalEquiv.toTensor2 w)),
      asymptotic_valuation_mono hℓ hG hGPos3 (S := tensor2 (tensor2 S T) (tensor2 z.toTensor2 w.toTensor2)) (T := tensor2 (tensor2 S z.toTensor2) (tensor2 T w.toTensor2))
        (IntRestricts.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [tensor2]; ring)
        (tensor_ne_zero (tensor_ne_zero hS hT) (tensor_ne_zero z.diagonal_product_ne_zero w.diagonal_product_ne_zero)),
      asymptotic_cost_tensor_le hℓ hG hGPos3 (tensor_ne_zero hS z.diagonal_product_ne_zero) (tensor_ne_zero hT w.diagonal_product_ne_zero),
      F.mul z.toTensor2 w.toTensor2 y z.diagonal_product_ne_zero w.diagonal_product_ne_zero]

theorem stabilized_cost_tensor_pow (n : ℕ) (h0 : T ≠ 0) : diagonalStabilizedCost F ℓ G (scale2 n T) y = n * diagonalStabilizedCost F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (le_stabilized_cost fun z => ?_)
    · simpa [F.pow] using
        stabilized_cost_le_val hℓ hG hGPos3 ht (T := scale2 0 T) (fun _ => ⟨1, by simp [scale2]⟩) (tensorPow_ne_zero h0 0)
    · push_cast
      linarith [ht z, asymptotic_valuation_mono hℓ hG hGPos3 (S := z.toTensor2) (T := tensor2 (scale2 0 T) z.toTensor2)
        (IntRestricts.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensor2, scale2]) z.diagonal_product_ne_zero]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (le_stabilized_cost fun z => ?_)) (le_stabilized_cost fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht (tensorPow_ne_zero h0 (n + 1)) ((IsDiagonalEquiv.toTensor2 z).scale2 (n + 1)),
      asymptotic_valuation_mono hℓ hG hGPos3 (tensorPow_tensor T z.toTensor2 (n + 1)).2
        (tensor_ne_zero (tensorPow_ne_zero h0 _) (tensorPow_ne_zero z.diagonal_product_ne_zero _)),
      asymptotic_cost_tensor_pow hℓ hG hGPos3 (tensor_ne_zero h0 z.diagonal_product_ne_zero) n.succ_pos, F.pow z.toTensor2 y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z) hm'.le
    have := asymptotic_cost_tensor_pow hℓ hG hGPos3 (tensor_ne_zero h0 z.diagonal_product_ne_zero) n.succ_pos
    have := asymptotic_valuation_mono hℓ hG hGPos3 (S := scale2 (n + 1) (tensor2 T z.toTensor2))
      (T := tensor2 (scale2 (n + 1) T) (tensor2 z.toTensor2 (scale2 n z.toTensor2)))
      (IntRestricts.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [scale2, tensor2, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (tensorPow_ne_zero (tensor_ne_zero h0 z.diagonal_product_ne_zero) _)
    push_cast at *
    linarith [asymptotic_cost_tensor_aux_le hℓ hG hGPos3 (tensorPow_ne_zero h0 (n + 1)) z.diagonal_product_ne_zero ((IsDiagonalEquiv.toTensor2 z).scale2 n),
      F.pow z.toTensor2 y n]

theorem stabilized_cost_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → diagonalStabilizedCost F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    diagonalStabilizedCost F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_common_stabilizing_tensor hℓ hG hGPos3 T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := asymptotic_cost_sum_le hGPos3 (fun i => tensor2 (T i) w.toTensor2) (s := s + ε + F.val (mkLabeled w.toTensor2 y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, tensor2])])
    (by rw [← tensor_sum_left T w.toTensor2]; exact tensor_ne_zero h0 w.diagonal_product_ne_zero)
  rw [← tensor_sum_left T w.toTensor2] at this
  linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 w]

theorem stabilized_cost_le_of_degeneration {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IntDegeneratesWith A e S T)
    (h0 : S ≠ 0) :
    diagonalStabilizedCost F ℓ G S y ≤ diagonalStabilizedCost F ℓ G T y :=
  le_stabilized_cost fun z => by
    obtain ⟨B, hB⟩ := h.tensor_right z.toTensor2
    linarith [stabilized_cost_le_candidate hℓ hG hGPos3 ht h0 z, asymptotic_cost_le_of_degeneration2 hℓ hG hGPos3 hB (tensor_ne_zero h0 z.diagonal_product_ne_zero)]

theorem stabilized_cost_diagonal_unit {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    diagonalStabilizedCost F ℓ G (tensor2 T (diagonalIndicator (A := M) U)) y =
      diagonalStabilizedCost F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.val_uniform (A := M) U y
  have hu0 := diagonal_ne_zero (A := M) U
  refine le_antisymm ?_ (le_stabilized_cost fun z => ?_)
  · linarith [stabilized_cost_tensor_le hℓ hG hGPos3 ht h0 hu0, stabilized_cost_le_val hℓ hG hGPos3 ht (integral_diagonal (A := M) U) hu0]
  · linarith [asymptotic_valuation_mono hℓ hG hGPos3 (tensor_assoc2 T (diagonalIndicator (A := M) U) z.toTensor2).2
        (tensor_ne_zero h0 (tensor_ne_zero hu0 z.diagonal_product_ne_zero)),
      stabilized_cost_le_aux_tensor hℓ hG hGPos3 ht h0 ((IsDiagonalEquiv.diagonalIndicator (M := M) U).tensor2 (IsDiagonalEquiv.toTensor2 z)),
      F.mul _ _ y hu0 z.diagonal_product_ne_zero]

def primeLocalFunctional : WeightedValuationBounds V where
  val T := diagonalStabilizedCost F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_nonneg2 _
  leGlobalBound U := ((ofFlat F y).leGlobalBound U).trans hG
  mono := stabilized_cost_mono hℓ hG hGPos3 ht
  comparison5 := stabilized_cost_tensor_le hℓ hG hGPos3 ht
  pow := stabilized_cost_tensor_pow hℓ hG hGPos3 ht
  sum_le T _ := stabilized_cost_sum_le hℓ hG hGPos3 ht T
  val_le_of_degenerates_with := stabilized_cost_le_of_degeneration hℓ hG hGPos3 ht
  unit := stabilized_cost_diagonal_unit hℓ hG hGPos3 ht
end cl

end AuxiliaryTheory.PlanarValuation
