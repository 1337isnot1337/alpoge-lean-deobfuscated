/- Reading edition
Defines the drop between valuation and an integral term and, via tensor powers, limiting
arguments and certificate data, bounds a log-prime weighted sum of drops by h plus j.
-/

module

public import P.Auxiliary.S.SequentialCertificateCombinatorsPart2
public import P.Auxiliary.P.PrimeExponentHeightBoundPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SequentialCertificate
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section totalIntegralDrop
variable {P : Type}

def totalIntegralDrop (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (mkLabeled T y) - valClosure F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hGPos3 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hGPos3

theorem valuation_deficit_congr (h : Equivalent S T) (hT : T ≠ 0) : totalIntegralDrop F ℓ G S y = totalIntegralDrop F ℓ G T y := by
  have hS := ne_zero_of_equivalent h hT
  rw [totalIntegralDrop, totalIntegralDrop, le_antisymm (F.mono _ _ y h.1.upper_companion hS) (F.mono _ _ y h.2.upper_companion hT),
    le_antisymm (asymptotic_valuation_mono hℓ hG hGPos3 h.1 hS) (asymptotic_valuation_mono hℓ hG hGPos3 h.2 hT)]

theorem valuation_deficit_le_tensor (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    totalIntegralDrop F ℓ G S y ≤ totalIntegralDrop F ℓ G (tensor2 S T) y := by
  rw [totalIntegralDrop, totalIntegralDrop, F.mul S T y hS hT]
  linarith [asymptotic_cost_tensor_le hℓ hG hGPos3 hS hT, asymptotic_cost_le hℓ hG hGPos3 hint hT]

theorem deficit_tensor_le_diagonal_product {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → DiagonalProductData V} {w : DiagonalProductData V}
    (hw : Equivalent w.toTensor2 (bigTensor fun i => (z i).toTensor2)) (hS : S ≠ 0) (i : ι) :
    totalIntegralDrop F ℓ G (tensor2 S (z i).toTensor2) y ≤ totalIntegralDrop F ℓ G (tensor2 S w.toTensor2) y := by
  have e : Equivalent (bigTensor fun j => (z j).toTensor2)
      (tensor2 (z i).toTensor2 (bigTensor fun j : {j // j ≠ i} => (z j).toTensor2)) :=
    Equivalent.of_equiv3 (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).toTensor2 fun v => x v j) i
  have hi := tensor_ne_zero hS (z i).diagonal_product_ne_zero
  have hR := bigTensor_ne_zero fun j : {j // j ≠ i} => (z j).diagonal_product_ne_zero
  have E := equivalent_trans (tensor3 ⟨IntRestricts.refl2 S, IntRestricts.refl2 S⟩ (equivalent_trans hw e))
    (symm3 (tensor_assoc2 S (z i).toTensor2 _))
  rw [valuation_deficit_congr hℓ hG hGPos3 E (tensor_ne_zero hi hR)]
  exact valuation_deficit_le_tensor hℓ hG hGPos3 hi hR (Integral.bigTensor fun _ => DiagonalProductData.curve_coordinates_integral_over_x _)

end totalIntegralDrop

theorem flat_val_diagonal_product_eq (F G : Flat) (z : DiagonalProductData V) (y : V → EuclideanPlane) :
    F.val (mkLabeled z.toTensor2 y) = G.val (mkLabeled z.toTensor2 y) := by
  rw [DiagonalProductData.toTensor2, F.bigTensor _ (fun _ => diagonal_ne_zero _), G.bigTensor _ (fun _ => diagonal_ne_zero _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.val_uniform, G.val_uniform]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [TensorValuation.g, F.preservesRelation2 _ _ fun u => isEmptyElim u, G.preservesRelation2 _ _ fun u => isEmptyElim u]
  · rw [F.g_eq_half_support_integral, G.g_eq_half_support_integral]

private theorem le_of_eventually_mul_le_mul_add {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem le_of_perturbed_le {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem exists_log_nat_between {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {Wi2 Wo : V → Type} [∀ v, Fintype (Wi2 v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, Wi2 v × Wo v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {epsilon4 h j c G : ℝ}

private theorem paired_pow_equivalent_tensor_pow (n : ℕ) : Equivalent (pairedTensorPow n O) (scale2 n O) :=
  Equivalent.of_equiv3 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem val_scale_eq_mul (h0 : O ≠ 0) (F : TensorValuation EuclideanPlane) (n : ℕ) :
    F.val (mkLabeled (pairedTensorPow n O) y) = n * F.val (mkLabeled O y) := by
  have hp := tensorPow_ne_zero h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (paired_pow_equivalent_tensor_pow n).1.upper_companion (ne_zero_of_equivalent (paired_pow_equivalent_tensor_pow n) hp))
    (F.mono _ _ y (paired_pow_equivalent_tensor_pow n).2.upper_companion hp)

private theorem flat_condition_paired_tensor_pow {F : TensorValuation EuclideanPlane} (h0 : O ≠ 0) (hEpsilonPos : 0 < epsilon4)
    (hLowerBound18 : HasUniformSpreadGain O y (F.val (mkLabeled O y) - epsilon4) c) {n : ℕ} (hn : 1 ≤ n) :
    HasUniformSpreadGain (pairedTensorPow n O) y (F.val (mkLabeled (pairedTensorPow n O) y) - epsilon4) (n * c) := by
  intro G' hG'
  rw [val_scale_eq_mul h0, val_scale_eq_mul h0] at hG'
  have h2 : F.val (mkLabeled O y) - epsilon4 ≤ G'.val (mkLabeled O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact flat_bound_of_reindex (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (HasSpreadGain.scale2 h0 (hLowerBound18 G' h2) n)

variable (C : MinimalFlatLiouvilleData) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : HasSequentialBound O ord h)
  (hEpsilonPos : 0 < epsilon4) (hj : 0 ≤ j) (hLowerBound18 : HasUniformSpreadGain O y (C.F.val (mkLabeled O y) - epsilon4) (outputLogSize Wo - j))
  (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hEpsilonPos hj hLowerBound18 hG hGPos3 hS

private theorem eventually_bound {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => eventually_exists_integral_approx (F := C.F.toTensorValuation)
    (hS ℓ hℓ) ((C.F.g_eq_half_support_integral y).le.trans hG) hGPos3 hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have hFamilyProperty : ∀ ℓ, Equivalent (fun x : ∀ v, (Fin n → Wi2 v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    Equivalent.of_equiv3 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, hRBound⟩ := exists_log_nat_between (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * outputLogSize Wo := by
    simp [outputLogSize, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := prime_power_log_sum_le_height C (T := pairedTensorPow n O) (fun x => hO.scale2 n _)
    (ne_zero_of_equivalent (paired_pow_equivalent_tensor_pow n) (tensorPow_ne_zero h0 n)) y (hh.pairedTensorPow n) hEpsilonPos (flat_condition_paired_tensor_pow h0 hEpsilonPos hLowerBound18 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun point =>
      (C.F.mono _ _ y (hFamilyProperty ℓ).1.upper_companion point).trans
        (((hU ℓ hℓ).2.2.2 ((hFamilyProperty ℓ).1.upper_companion.ne_zero_of_ne_zero point)).trans_eq (by rw [val_scale_eq_mul h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [totalIntegralDrop]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem log_weighted_drop_sum_le : ∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G O y ≤ h + j :=
  le_of_perturbed_le (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => le_of_eventually_mul_le_mul_add <|
    eventually_bound C hO h0 hh hEpsilonPos hj hLowerBound18 hG hGPos3 hS hκ (η := (Flat.halfSupportIntegral y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem HasSequentialCertificate.sum_log_mul_deficit_le (C : MinimalFlatLiouvilleData) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {epsilon4 h j G : ℝ} (hEpsilonPos : 0 < epsilon4)
    (hj : 0 ≤ j) (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G)
    (hValid10 : HasSequentialCertificate T y ord h j {F | C.F.val (mkLabeled T y) - epsilon4 ≤ F.val (mkLabeled T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * totalIntegralDrop C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨Wi2, Wo, _, _, O, targetMap, hh, hLowerBound18⟩ := hValid10
  have hAuxEq := ne_zero_of_equivalent targetMap h0
  have hFlatEvalEq : ∀ F' : Flat, F'.val (mkLabeled O y) = F'.val (mkLabeled T y) := fun F' =>
    le_antisymm (F'.mono _ _ y targetMap.1.upper_companion hAuxEq) (F'.mono _ _ y targetMap.2.upper_companion h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (valuation_deficit_congr (hS ℓ hℓ) ((C.F.g_eq_half_support_integral y).le.trans hG) hGPos3 targetMap h0)]
  exact log_weighted_drop_sum_le C (targetMap.1.curve_coordinates_integral_over_x hT) hAuxEq hh hEpsilonPos hj
    (fun G' hG' => hLowerBound18 G' (by simpa only [hFlatEvalEq, Set.mem_setOf_eq] using hG')) hG hGPos3 hS

end AuxiliaryTheory.PlanarValuation.SequentialCertificate
