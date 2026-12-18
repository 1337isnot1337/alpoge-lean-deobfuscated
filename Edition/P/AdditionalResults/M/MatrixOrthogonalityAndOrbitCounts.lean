/- Reading edition
Combines orthogonality for the trace–adjugate pairing, determinant fiber counts and
special linear group orbit estimates to bound exponentially weighted sums over triangular
matrices.
-/

module
public import P.AdditionalResults.M.MatrixSubspacesAndModularProducts
public import P.Consequences.H.HeckeSumsAndDeterminantFiberBounds
public import P.Consequences.S.SecondCuspOrderExponentialEstimate
import all P.Consequences.S.SecondCuspOrderExponentialEstimate

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p} {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p} {R : LevelSubspace p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ} {X B : ModMatrix p}

def tracePairingBilinForm (p : ℕ) [Fact p.Prime] : LinearMap.BilinForm (ZMod p) (ModMatrix p) :=
  LinearMap.mk₂ _ (fun Y X => traceAdjugatePairing X Y) (fun _ _ _ => trace_pairing_add_right _ _ _) (fun _ _ _ => trace_pairing_smul_right _ _ _)
    (fun _ _ _ => trace_pairing_add_left _ _ _) fun _ _ _ => by simp only [trace_pairing_eq_entries, Matrix.smul_apply, smul_eq_mul]; ring
def SubmoduleModel (U : Sub p) : Sub p := (tracePairingBilinForm p).orthogonal U
theorem mem_orthogonal_iff2 : X ∈ SubmoduleModel U ↔ OrthogonalToSubspace U X := Iff.rfl
theorem trace_pairing_is_refl : (tracePairingBilinForm p).IsRefl := fun _ _ h => (trace_pairing_symm _ _).trans h
theorem trace_pairing_nondegenerate : (tracePairingBilinForm p).Nondegenerate := (trace_pairing_is_refl (p := p)).nondegenerate_iff_separatingLeft.2 fun _ h =>
  by_contra fun k => (exists_trace_pairing_ne_zero k).elim fun Y a => a (h Y)
theorem finrank_orthogonal2 (U : Sub p) : finrank (ZMod p) (SubmoduleModel U) = 4 - finrank (ZMod p) U :=
  (LinearMap.BilinForm.finrank_orthogonal trace_pairing_nondegenerate U).trans (by simp [finrank_matrix])
theorem det_add_smul (X Y : ModMatrix p) (k : ZMod p) : (X + k • Y).det = X.det + k * traceAdjugatePairing X Y + k ^ 2 * Y.det := by
  simp only [det_fin_two, trace_pairing_eq_entries, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem le_orthogonal_of_all_singular (h : ¬ ∃ B ∈ W, B.det ≠ 0) : W ≤ SubmoduleModel W := fun X a Y b => by
  push Not at h
  show traceAdjugatePairing X Y = 0
  simpa [h _ a, h _ b, h _ (W.add_mem a b)] using (det_add_smul X Y 1).symm
theorem exists_det_ne_zero_of_schemeClass (h : IsAdmissibleSubspace i U) : (∃ B ∈ U, B.det ≠ 0) ∧ (i = 2 → ∃ B ∈ SubmoduleModel U, B.det ≠ 0) := by
  have a : ∃ B ∈ U, B.det ≠ 0 := h.2.elim (fun a => by_contra fun k => by
    have := Submodule.finrank_mono (le_orthogonal_of_all_singular k); rw [finrank_orthogonal2, h.1, a.1] at this; omega) And.right
  refine ⟨a, fun e => by_contra fun k => k ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_eq ((le_orthogonal_of_all_singular k).trans_eq (LinearMap.BilinForm.orthogonal_orthogonal trace_pairing_nondegenerate trace_pairing_is_refl U))
    (by rw [finrank_orthogonal2, h.1, e])]

theorem card_subspace_eq_pow_finrank (W : Sub p) : (#{A | A ∈ W} : ℝ) = p ^ finrank (ZMod p) W := by
  rw [← Fintype.card_subtype, card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow]

theorem det_fiber_card_mul_prime_le (s : ZMod p) (h : s ≠ 0 ∨ ∃ B ∈ W, B.det ≠ 0) :
    (#{A | A ∈ W ∧ A.det = s} : ℝ) * p ≤ 2 * p ^ finrank (ZMod p) W := by
  by_cases k : ∃ B ∈ W, B.det ≠ 0
  swap
  · rw [filter_false_of_mem fun A _ (a : A ∈ W ∧ A.det = s) => k ⟨A, a.1, a.2 ▸ h.resolve_right k⟩]; simp
  obtain ⟨B, a, e⟩ := k
  rw [← card_subspace_eq_pow_finrank, mul_comm 2]
  have := card_le_mul_card_image_of_maps_to (s := ({A | A ∈ W ∧ A.det = s} : Finset _) ×ˢ (univ : Finset (ZMod p)))
    (t := {A | A ∈ W}) (f := fun z => z.1 - z.2 • B) (fun z a' => by
      simpa using W.sub_mem (mem_filter.1 (mem_product.1 a').1).2.1 (W.smul_mem _ a)) 2 fun A _ => not_lt.1 fun l => by
    obtain ⟨⟨_, u⟩, ⟨_, v⟩, ⟨_, w⟩, hu, hWitness, hw, n1, hUNeW, hVNeW⟩ := two_lt_card_iff.1 l
    simp only [mem_filter, mem_product, mem_univ, true_and, and_true, sub_eq_iff_eq_add] at hu hWitness hw
    obtain ⟨⟨-, hu⟩, rfl⟩ := hu; obtain ⟨⟨-, hWitness⟩, rfl⟩ := hWitness; obtain ⟨⟨-, hw⟩, rfl⟩ := hw
    rw [det_add_smul] at hu hWitness hw
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero e (sub_ne_zero.2 fun k : u = v => n1 (k ▸ rfl)))
      (sub_ne_zero.2 fun k : u = w => hUNeW (k ▸ rfl))) (sub_ne_zero.2 fun k : v = w => hVNeW (k ▸ rfl)) ?_
    linear_combination (v - w) * hu - (u - w) * hWitness + (u - v) * hw
  rw [card_product, card_univ, ZMod.card, mul_comm 2] at this
  exact_mod_cast this

theorem action_fiber_card_mul_le {G α ι : Type} [Group G] [Fintype G] [Fintype ι] (f : G → α → α) (hf : ∀ h g x, f (h * g) x = f h (f g x))
    (x a : α) (h : ι → G) (hi : Function.Injective fun i => f (h i) a) : #{g | f g x = a} * Fintype.card ι ≤ Fintype.card G := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun z => h z.2 * z.1) (fun _ _ => mem_univ _) fun z u z' v e => ?_
  have := congrArg (f · x) e
  simp only [hf, (mem_filter.1 (mem_product.1 u).1).2, (mem_filter.1 (mem_product.1 v).1).2] at this
  exact Prod.ext (by simpa [hi this] using e) (hi this)

theorem exists_sl_mul_entry_ne_zero (h : B ≠ 0) : ∃ g k : SL(2, ZMod p), (g.1 * B * k.1) 0 0 ≠ 0 := by
  by_contra! a
  let S : SL(2, ZMod p) := ⟨!![0, 1; -1, 0], by simp⟩
  have := a 1 1; have := a S 1; have := a 1 S; have := a S S
  refine h (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [S, mul_apply, vecMul, dotProduct])

theorem sl_mul_ne_zero (h : X ≠ 0) (g k : SL(2, ZMod p)) : g.1 * X * k.1 ≠ 0 := fun e => h (by
  simpa [Matrix.mul_assoc, mul_adjugate, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul] using congrArg ((g⁻¹).1 * · * (k⁻¹).1) e)

theorem eval2 (h : X ≠ 0) (B : ModMatrix p) : (#{g : SL(2, ZMod p) | g.1 * X = B} : ℝ) * p ^ 2 ≤ 2 * Fintype.card SL(2, ZMod p) ∧
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 = B} : ℝ) * p ^ 3 ≤ 2 * Fintype.card SL(2, ZMod p) ^ 2 := by
  by_cases e : B = 0
  · rw [filter_false_of_mem fun g _ a => sl_mul_ne_zero h g 1 (by simpa [e] using a), filter_false_of_mem fun z _ a => sl_mul_ne_zero h _ _ (a.trans e)]
    simp
  obtain ⟨g, k, a⟩ := exists_sl_mul_entry_ne_zero e
  let L : {x : ZMod p // ¬ x = 0} × ZMod p → SL(2, ZMod p) := fun z => ⟨!![z.1.1, 0; z.2, z.1.1⁻¹], by simp [z.1.2]⟩
  let T : ZMod p → SL(2, ZMod p) := fun z => ⟨!![1, z; 0, 1], by simp⟩
  have inj : Function.Injective fun z : ({x : ZMod p // ¬ x = 0} × ZMod p) × ZMod p => (L z.1).1 * (g.1 * B * k.1) * (T z.2).1 := by
    generalize g.1 * B * k.1 = C at a
    rintro ⟨⟨⟨u, hu⟩, s⟩, v⟩ ⟨⟨⟨u', _⟩, s'⟩, v'⟩ e
    obtain rfl : u = u' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 0) 0
    obtain rfl : s = s' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 1) 0
    obtain rfl : v = v' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 0) 1
    rfl
  have h1 := action_fiber_card_mul_le (fun (g : SL(2, ZMod p)) (X : ModMatrix p) => g.1 * X) (fun _ _ _ => Matrix.mul_assoc _ _ _) X B (L · * g)
    fun z z' e => congrArg Prod.fst (@inj (z, 0) (z', 0) (by
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using congrArg (· * k.1 * (T 0).1) e))
  have h2 := action_fiber_card_mul_le (fun (z : SL(2, ZMod p) × SL(2, ZMod p)) (X : ModMatrix p) => z.1.1 * X * (z.2⁻¹).1)
    (fun _ _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]) X B
    (fun z => (L z.1 * g, (k * T z.2)⁻¹)) fun z z' e => inj (by
      simpa only [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using e)
  have p2 := (Fact.out : p.Prime).two_le
  have q : p ≤ 2 * (p - 1) := by omega
  simp only [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card] at h1 h2
  generalize p - 1 = q at *
  exact_mod_cast And.intro (le_trans (by rw [mul_left_comm, ← mul_assoc 2, sq]; gcongr) (Nat.mul_le_mul_left 2 h1))
    (le_trans (by rw [mul_left_comm, ← mul_assoc 2, ← mul_assoc 2, pow_three']; gcongr)
      (Nat.mul_le_mul_left 2 (h2.trans_eq (sq _).symm)))

noncomputable def countSL2MapsInto (W : Sub p) (X : ModMatrix p) : ℝ := #{g : SL(2, ZMod p) | g.1 * X ∈ W}

theorem sum_orbitCount_singular_le {ι : Type} [Fintype ι] (X : ι → ModMatrix p) (h0 : ∀ l, X l ≠ 0 ∧ (X l).det = 0)
    (h : ∀ l l', (∀ v, X l *ᵥ v = 0 → X l' *ᵥ v = 0) → l = l') :
    ∑ l, countSL2MapsInto W (X l) ≤ #{A | A ∈ W ∧ A.det = 0} * (2 * Fintype.card SL(2, ZMod p) / p ^ 2) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine (sum_le_sum (g := fun l => ∑ A with A ∈ W ∧ A.det = 0, (#{g : SL(2, ZMod p) | g.1 * X l = A} : ℝ)) fun l _ => ?_).trans ?_
  · rw [countSL2MapsInto, ← Nat.cast_sum, Nat.cast_le]
    exact le_trans (card_le_card fun g a => mem_biUnion.2 ⟨g.1 * X l, by simpa [(h0 l).2] using a, by simp⟩) card_biUnion_le
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun A _ => ?_
  by_cases k : ∃ (l : ι) (g : SL(2, ZMod p)), g.1 * X l = A
  · obtain ⟨l, g, rfl⟩ := k
    rw [sum_eq_single l (fun l' _ n => ?_) (by simp), le_div_iff₀ (by positivity)]
    · exact (eval2 (h0 l).1 _).1
    · rw [filter_false_of_mem fun g' _ e => n (h _ _ fun v a => eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)
        (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, a, mulVec_zero])), card_empty, Nat.cast_zero]
  · rw [sum_eq_zero fun l _ => by rw [filter_false_of_mem fun g _ e => k ⟨l, g, e⟩, card_empty, Nat.cast_zero]]
    positivity

theorem det_fiber_card_le_pow_finrank (W : Sub p) (s : ZMod p) : (#{A | A ∈ W ∧ A.det = s} : ℝ) ≤ p ^ finrank (ZMod p) W :=
  (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ => And.left))).trans_eq (card_subspace_eq_pow_finrank W)

theorem orbitCount_le_card_SL2 (W : Sub p) (X : ModMatrix p) : countSL2MapsInto W X ≤ Fintype.card SL(2, ZMod p) := Nat.cast_le.2 (card_le_univ _)

theorem rank_one_kernel_determines_chart {u : Fin 2 → ZMod p} (h : u ≠ 0) (l : Option (ZMod p)) : (cuspRankOne 0 l u ≠ 0 ∧ (cuspRankOne 0 l u).det = 0) ∧
    ∀ l' u', (∀ v, cuspRankOne 0 l' u' *ᵥ v = 0 → cuspRankOne 0 l u *ᵥ v = 0) → l' = l := by
  simp only [cuspRankOne, if_true, vecMulVec_mulVec, op_smul_eq_smul, smul_eq_zero, h, or_false]
  refine ⟨⟨vecMulVec_ne_zero h (by cases l <;> simp [cuspMatrix, funext_iff]), by simp [det_fin_two, vecMulVec_apply]; ring⟩,
    fun l' u' a => ?_⟩
  have := a ![cuspMatrix l' 1 1, -cuspMatrix l' 1 0] (.inl (by simp [dotProduct]; ring))
  cases l <;> cases l' <;> simp_all [cuspMatrix, dotProduct, add_neg_eq_zero]

theorem weighted_triangular_orbit_sum_le {v ρ : ℝ} (hWitness : 0 < v) (hRhoNonneg24 : 0 ≤ ρ) (M : ℕ)
    (hρ : ∀ u, u ≠ 0 → countSL2MapsInto W (cuspRankOne 0 none u) ≤ Fintype.card SL(2, ZMod p) * ρ) :
    ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, ∑ b, (a : ℝ) * (exp (-(v * (a * d))) * countSL2MapsInto W (upperTriangular a b d)) ≤
      Fintype.card SL(2, ZMod p) / v ^ 2 * (12 * p ^ finrank (ZMod p) W / p ^ 3 + 2 * ρ + 2 / p ^ 3) := by
  have hp := (Fact.out : p.Prime).pos
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
  have hG := prime_cube_le_twice_card_sl (p := p)
  have s1 := double_sum_mul_exp_neg_le hWitness M
  have s2 : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ d then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤ 2 / (v * p) ^ 2 :=
    (sum_le_sum fun a _ => (sum_dvd_le_sum_multiples hp M fun d => by positivity).trans_eq (sum_congr rfl fun d _ => by
      push_cast; ring_nf)).trans (double_sum_mul_exp_neg_le (by positivity) M)
  have hDivSumLe : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ a then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤ p * (2 / (v * p) ^ 2) := by
    simp only [sum_ite_irrel, sum_const_zero]
    refine ((sum_dvd_le_sum_multiples hp M fun a => by positivity).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (double_sum_mul_exp_neg_le (by positivity) M) (by positivity))
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by push_cast; ring_nf
  have hBothDivSumLe : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤
      p * (2 / (v * p ^ 2) ^ 2) := by
    refine ((double_sum_dvd_le_sum_multiples hp M fun a d => by positivity).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (double_sum_mul_exp_neg_le (by positivity) M) (by positivity))
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by push_cast; ring_nf
  have hw := det_fiber_card_le_pow_finrank W 0
  have key : ∀ a d : ℕ, ∑ b, countSL2MapsInto W (upperTriangular a b d) ≤ 2 * p ^ finrank (ZMod p) W + p ^ finrank (ZMod p) W *
      (2 * Fintype.card SL(2, ZMod p) / p ^ 2) * (if p ∣ d then 1 else 0) + p * (Fintype.card SL(2, ZMod p) * ρ) *
      (if p ∣ a then 1 else 0) + Fintype.card SL(2, ZMod p) * if p ∣ a ∧ p ∣ d then 1 else 0 := fun a d => by
    simp only [← ZMod.natCast_eq_zero_iff]
    by_cases ha : (a : ZMod p) = 0
    · refine (sum_le_sum (g := fun b => Fintype.card SL(2, ZMod p) * ρ + if b = 0 then (Fintype.card SL(2, ZMod p) *
        if (d : ZMod p) = 0 then 1 else 0 : ℝ) else 0) fun b _ => ?_).trans ?_
      · by_cases k : b = 0 ∧ (d : ZMod p) = 0
        · exact (orbitCount_le_card_SL2 _ _).trans (by simp only [k, if_true, mul_one, le_add_iff_nonneg_left]; positivity)
        · refine le_trans (le_of_eq_of_le (congrArg _ ?_) (hρ ![b, d] (by simpa using k))) (le_add_of_nonneg_right (by positivity))
          ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangular, cuspRankOne, cuspMatrix, vecMulVec_apply, ha]
      · simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, ha, true_and]
        split_ifs <;> linarith [show (0 : ℝ) ≤ p ^ finrank (ZMod p) W by positivity,
          show (0 : ℝ) ≤ p ^ finrank (ZMod p) W * (2 * Fintype.card SL(2, ZMod p) / p ^ 2) by positivity]
    simp only [ha, false_and, if_false, mul_zero, add_zero]
    split_ifs with hd
    · refine (sum_orbitCount_singular_le _ (fun b => ⟨fun e => ha (by simpa [upperTriangular] using congrFun (congrFun e 0) 0), by simp [upperTriangular, hd]⟩)
        fun b b' k => ?_).trans (le_add_of_nonneg_of_le (by positivity) (by rw [mul_one]; gcongr))
      have := congrFun (k ![b, -a] (by ext i; fin_cases i <;> simp [upperTriangular, hd, mulVec, dotProduct, mul_comm])) 0
      simpa [upperTriangular, mulVec, dotProduct, ha, mul_comm, add_neg_eq_zero] using this
    · refine (sum_le_card_nsmul _ _ _ fun b _ => Nat.cast_le.2 (card_le_card_of_injOn (t := {A | A ∈ W ∧ A.det = a * d})
        (fun g => g.1 * upperTriangular a b d) (fun g k => by simpa [upperTriangular, g.2] using (mem_filter.1 k).2) fun g _ g' _ e => Subtype.ext
        (((isUnit_iff_isUnit_det _).2 (by simp [upperTriangular, ha, hd])).mul_right_cancel e))).trans ?_
      simpa [mul_comm] using det_fiber_card_mul_prime_le (W := W) (a * d) (.inl (mul_ne_zero ha hd))
  simp only [← mul_assoc _ _ (countSL2MapsInto W _), ← mul_sum _ _ (_ * exp _)]
  refine (sum_le_sum fun a _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (key a d) (by positivity)).trans ?_
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have hGNonneg : 0 ≤ G := by linarith [pow_nonneg (zero_le_one.trans p1) 3]
  have hCardNonneg : (0 : ℝ) ≤ p ^ finrank (ZMod p) W := by positivity
  generalize (p : ℝ) ^ finrank (ZMod p) W = w at *
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 (a := 2 * w) (by positivity))
    (mul_le_mul_of_nonneg_left s2 (a := w * (2 * G / p ^ 2)) (by positivity))) (mul_le_mul_of_nonneg_left hDivSumLe (a := p * (G * ρ))
    (by positivity))) (mul_le_mul_of_nonneg_left hBothDivSumLe hGNonneg)).trans ?_)
  · simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by split_ifs <;> ring
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hG (mul_nonneg hCardNonneg (zero_le_one.trans p1)), mul_le_mul_of_nonneg_left p1 (mul_nonneg hCardNonneg hGNonneg)]

theorem sum_weight_eq {κ : Type} [Fintype κ] (f : κ → ModMatrix p) (x : ℝ) : ∑ z, wt i y U (f z) x =
    exp (-(2 * π / √y * x)) * #{z | f z ∈ U} + y / p ^ (4 - i) * (exp (-(2 * π * √y / p ^ 2 * x)) * #{z | f z ∈ SubmoduleModel U}) := by
  simp only [wt, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mem_orthogonal_iff2]
  ring_nf

end LargeGaloisImages.E
