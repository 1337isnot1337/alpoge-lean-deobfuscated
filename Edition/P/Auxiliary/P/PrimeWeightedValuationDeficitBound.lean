/- Reading edition
Uses paired tensor powers and limiting estimates to bound the sum of prime valuation
deficits weighted by log primes for integral tensors admitting sequential certificates.
-/

module

public import P.Auxiliary.S.SequentialTensorBoundCertificates
public import P.Auxiliary.P.PrimePowerCongruenceHeightBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SequentialTensorBounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section totalIntegralDrop
variable {P : Type}

def totalIntegralDrop (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (mkLabeled T y) - asymptoticValuation F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hGPos3 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hGPos3

theorem valuation_deficit_congr (h : Equivalent S T) (hT : T ≠ 0) : totalIntegralDrop F ℓ G S y = totalIntegralDrop F ℓ G T y := by
  rw [totalIntegralDrop, totalIntegralDrop, F.congr h,
    le_antisymm (asymptotic_valuation_mono hℓ hG hGPos3 h.1 (ne_zero_of_equivalent h hT)) (asymptotic_valuation_mono hℓ hG hGPos3 h.2 hT)]

theorem valuation_deficit_le_tensor (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    totalIntegralDrop F ℓ G S y ≤ totalIntegralDrop F ℓ G (tensor2 S T) y := by
  rw [totalIntegralDrop, totalIntegralDrop, F.mul _ _ y hS hT]
  linarith [asymptotic_cost_tensor_le hℓ hG hGPos3 hS hT, asymptotic_cost_le hℓ hG hGPos3 hint hT]

theorem deficit_tensor_le_diagonal_product {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → DiagonalProductData V} {w : DiagonalProductData V}
    (hw : Equivalent w.toTensor2 (bigTensor fun i => (z i).toTensor2)) (hS : S ≠ 0) (i : ι) :
    totalIntegralDrop F ℓ G (tensor2 S (z i).toTensor2) y ≤ totalIntegralDrop F ℓ G (tensor2 S w.toTensor2) y := by
  let r := bigTensor fun k : {k // k ≠ i} => (z k).toTensor2
  have hr : r ≠ 0 := bigTensor_ne_zero fun k => (z k).diagonal_product_ne_zero
  have hsplit : Equivalent (bigTensor fun i => (z i).toTensor2) (tensor2 (z i).toTensor2 r) :=
    Equivalent.of_equiv3 (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : Equivalent (tensor2 (tensor2 S (z i).toTensor2) r) (tensor2 S w.toTensor2) := equivalent_trans (tensor_assoc2 ..)
    (tensor3 ⟨IntRestricts.refl2 S, IntRestricts.refl2 S⟩ (symm3 (equivalent_trans hw hsplit)))
  rw [← valuation_deficit_congr hℓ hG hGPos3 he (tensor_ne_zero hS w.diagonal_product_ne_zero)]
  exact valuation_deficit_le_tensor hℓ hG hGPos3 (tensor_ne_zero hS (z i).diagonal_product_ne_zero) hr (Integral.bigTensor fun k => (z k).curve_coordinates_integral_over_x)

end totalIntegralDrop

theorem flat_val_diagonal_product_eq (F G : Flat) (z : DiagonalProductData V) (y : V → EuclideanPlane) : F.val (mkLabeled z.toTensor2 y) = G.val (mkLabeled z.toTensor2 y) := by
  rw [DiagonalProductData.toTensor2, F.bigTensor _ fun _ => diagonal_ne_zero _, G.bigTensor _ fun _ => diagonal_ne_zero _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.val_uniform, G.val_uniform]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [TensorValuation.g, TensorValuation.g, F.preservesRelation2 _ _ fun u => hS.elim u, G.preservesRelation2 _ _ fun u => hS.elim u]
  · rw [F.g_eq_half_support_integral, G.g_eq_half_support_integral]

private theorem le_of_eventually_mul_le_mul_add {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem le_of_perturbed_le {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem exists_log_nat_between {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {Input2 Wo : V → Type} [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, Input2 v × Wo v) → ℚ}
  {y : V → EuclideanPlane} {ord : V → ℕ} {spreadMargin h j c G : ℝ}

private def pairedPowerEquiv (n : ℕ) (v : V) : (Fin n → Input2 v) × (Fin n → Wo v) ≃ (Fin n → Input2 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)] in
private theorem paired_tensor_pow_eq_tensor_pow (n : ℕ) (x) : pairedTensorPow n O x = scale2 n O fun v => pairedPowerEquiv n v (x v) := rfl

private theorem val_paired_tensor_pow (F : TensorValuation EuclideanPlane) (n : ℕ) : F.val (mkLabeled (pairedTensorPow n O) y) = n * F.val (mkLabeled O y) := by
  rw [F.congr (Equivalent.of_equiv3 _ (paired_tensor_pow_eq_tensor_pow n)), F.pow]

private theorem flat_condition_paired_tensor_pow {F : TensorValuation EuclideanPlane} (h0 : O ≠ 0) (hMarginPos : 0 < spreadMargin) (hSpreadGain : HasUniformSpreadGain O y (F.val (mkLabeled O y) - spreadMargin) c)
    {n : ℕ} (hn : 1 ≤ n) : HasUniformSpreadGain (pairedTensorPow n O) y (F.val (mkLabeled (pairedTensorPow n O) y) - spreadMargin) (n * c) := by
  intro G hG
  refine flat_bound_of_reindex _ (paired_tensor_pow_eq_tensor_pow n) ((hSpreadGain G ?_).scale2 h0 n)
  rw [val_paired_tensor_pow, val_paired_tensor_pow] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem output_log_size_pow (n : ℕ) : outputLogSize (fun v => Fin n → Wo v) = n * outputLogSize Wo := by
  simp [outputLogSize, mul_sum]

variable (C : MinimalFlatLiouvilleData) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : HasSequentialBound O ord h) (hMarginPos : 0 < spreadMargin)
  (hj : 0 ≤ j) (hSpreadGain : HasUniformSpreadGain O y (C.F.val (mkLabeled O y) - spreadMargin) (outputLogSize Wo - j)) (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hMarginPos hj hSpreadGain hG hGPos3 hS

private theorem eventually_scaled_deficit_sum_le {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (totalIntegralDrop C.F.toTensorValuation ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.g_eq_half_support_integral y).trans_le hG
  have hEventuallyAll := (eventually_all_finset S).2 fun ℓ hℓ => PlanarValuation.eventually_exists_integral_approx (hS ℓ hℓ) hg hGPos3 hO h0 hκ.1
  filter_upwards [hEventuallyAll, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU hUSpec11 hb hValEq14 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hLogRLower, hLogRUpper⟩ := exists_log_nat_between (mul_nonneg n.cast_nonneg hj)
  have he := Equivalent.of_equiv3 _ (paired_tensor_pow_eq_tensor_pow (O := O) n)
  have core := prime_power_log_sum_le_height C (he.1.curve_coordinates_integral_over_x (hO.scale2 n)) (ne_zero_of_equivalent he (tensorPow_ne_zero h0 n)) y (hh.pairedTensorPow n) hMarginPos
    (flat_condition_paired_tensor_pow h0 hMarginPos hSpreadGain hn1) hR ((output_log_size_pow n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => pairedPowerEquiv n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => hUSpec11 ℓ hℓ _, fun hLocal => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (totalIntegralDrop C.F.toTensorValuation ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : Equivalent (fun x => U ℓ fun v => pairedPowerEquiv n v (x v)) (U ℓ) := Equivalent.of_equiv3 _ fun _ => rfl
    rw [C.F.congr hU', val_paired_tensor_pow]
    exact hValEq14 ℓ hℓ (hU'.1.upper_companion.ne_zero_of_ne_zero hLocal)

private theorem sum_log_mul_integral_drop_le : ∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G O y ≤ h + j := by
  refine le_of_perturbed_le (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.halfSupportIntegral y * Real.log 4 + 1) / κ
  have hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine le_of_eventually_mul_le_mul_add (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((eventually_scaled_deficit_sum_le C hO h0 hh hMarginPos hj hSpreadGain hG hGPos3 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (totalIntegralDrop C.F.toTensorValuation ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem HasSequentialCertificate.sum_log_mul_deficit_le (C : MinimalFlatLiouvilleData) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {spreadMargin h j G : ℝ} (hMarginPos : 0 < spreadMargin) (hj : 0 ≤ j) (hG : Flat.halfSupportIntegral y ≤ G)
    (hGPos3 : 0 < G) (hAlternative : HasSequentialCertificate T y ord h j {F | C.F.val (mkLabeled T y) - spreadMargin ≤ F.val (mkLabeled T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨Input2, Wo, _, _, O, he, hh, hSpreadGain⟩ := hAlternative
  have hValDiff : HasUniformSpreadGain O y (C.F.val (mkLabeled O y) - spreadMargin) (outputLogSize Wo - j) := fun F hF =>
    hSpreadGain F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (SequentialTensorBounds.sum_log_mul_integral_drop_le C (he.1.curve_coordinates_integral_over_x hT) (ne_zero_of_equivalent he h0) hh hMarginPos hj hValDiff hG hGPos3 hS)
  rw [valuation_deficit_congr (hS ℓ hℓ) ((C.F.g_eq_half_support_integral y).trans_le hG) hGPos3 he h0]

end AuxiliaryTheory.PlanarValuation.SequentialTensorBounds
