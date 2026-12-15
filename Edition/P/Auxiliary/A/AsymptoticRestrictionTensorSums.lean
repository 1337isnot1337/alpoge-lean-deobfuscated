/- Reading edition
Develops asymptotic restriction between rational tensors, showing it is preserved under
adding disjointly supported terms and under sums of tagged tensors, using integrality and
nonzero hypotheses.
-/

module

public import P.Auxiliary.I.IntegerRestrictionAndBinomialTensorPowers

@[expose] public section

open Finset

namespace AuxiliaryTheory

open AuxiliaryResults10

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : GrowthClass}

omit [∀ v, Fintype (X v)] in
theorem AsympRestricts.eq_zero_of_restricts_zero {S : (∀ v, X v) → ℚ} (h : AsympRestricts O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, hDataZ⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := hDataZ fun v _ => x v
  simp [signedLocalApply, localApply, scale2] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem uniform_bounded_expansion_tensor_pow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : AsympRestricts O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.HoldsAbove fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 k S)
        (scale2 k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + coeffAbsSum2 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := coeffAbsSum_nonneg T
  refine (GrowthClass.HoldsAbove.scale_transfer_props (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hKCastNonneg := Nat.cast_nonneg (α := ℝ) k
  by_cases hUpper13 : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left hUpper13 (by positivity : 0 ≤ L * C)]
  · refine (boundedExpansion_zero_acc_tensorPow (scale2 k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((pow_le_exp_mul hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [card_pi_fin_arrow, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (pow_le_exp_mul (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem DisjointSupport.asymp_restricts_add {S T R : (∀ v, X v) → ℚ} (hA : DisjointSupport T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : AsympRestricts O S T) : AsympRestricts O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := uniform_bounded_expansion_tensor_pow hT h0 h
  refine AsympRestricts.of_exp_approx hTR (r + coeffAbsSum2 R) fun η hη => ?_
  have hl := coeffAbsSum_nonneg R
  refine (((hr (η / 2) (by positivity) (2 + coeffAbsSum2 R) (by linarith)).conj2
    (O.holdsAbove_const_le (2 * 2 / (η / 2) ^ 2))).conj2 (O.holdsAbove_const_le 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := BoundedExpansion.compose_sum (θ := θ) (S := scale2 n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [tensorPow_add_eq_sum_binomTerm, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.boundedExpansion_binomTerm hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have hNCastNonneg := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) hNCastNonneg
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := linear_le_exp_of_large (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem integral_finset_sum2 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem asymp_restricts_sum_of_tagged_support {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (hSSupport2 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (hTSupport : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, AsympRestricts O (S i) (T i)) :
    AsympRestricts O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, AsympRestricts O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using AsympRestricts.of_ratRestricts (integral_finset_sum2 _ hS) (RatRestricts.refl2 _)
  | insert j s hj ih =>
    have hE := integral_finset_sum2 univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := integral_finset_sum2 (univ.erase j) (hP s)
    refine DisjointSupport.asymp_restricts_add ⟨fun v a => μ v a = some j, hTSupport j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [hTSupport i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [hSSupport2 i x hx v]

def taggedTensor {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem integral_taggedTensor (h : Integral S) : Integral (taggedTensor o g S) := fun z => by
  unfold taggedTensor
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem tagged_tensor_int_restricts : IntRestricts (taggedTensor o g S) S :=
  IntRestricts.sub2 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [taggedTensor, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem tag_eq_of_tagged_tensor_ne_zero {z : ∀ v, Option ι × A v} (h : taggedTensor o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra hWitness
  exact h (if_neg fun h' => hWitness (h' v))

theorem tagged_tensor_apply_same_tag (a : ∀ v, A v) : taggedTensor o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem sum_restricts_sigma_of_integral {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AsympRestricts O (S i) (T i)) : AsympRestricts O (∑ i, S i) (sigmaTensor T) := by
  have hD := Integral.sigmaTensor fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact AsympRestricts.of_ratRestricts hD (intRestricts_zero _).upper_companion
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := asymp_restricts_sum_of_tagged_support (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => taggedTensor none (fun v a => a.1) (S i))
    (T := fun i => taggedTensor (some i) (fun v a => a.2 i) (T i))
    (fun i => integral_taggedTensor (hS i))
    (fun i => ⟨integral_taggedTensor (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [tagged_tensor_apply_same_tag]; exact hy i⟩⟩)
    (fun i x hx v => tag_eq_of_tagged_tensor_ne_zero hx v) (fun i x hx v => tag_eq_of_tagged_tensor_ne_zero hx v) fun i =>
      AsympRestricts.ratRestricts_trans (integral_taggedTensor (hT i).1) tagged_tensor_int_restricts.upper_companion
        ((h i).trans_ratRestricts (integral_taggedTensor (hT i).1)
        (RatRestricts.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [taggedTensor]))
  exact AsympRestricts.ratRestricts_trans hD
    (RatRestricts.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, taggedTensor])
    (key.trans_ratRestricts hD (RatRestricts.sum_le_sigma fun i => tagged_tensor_int_restricts.upper_companion))

theorem sum_asymp_restricts_sigma_tensor {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, AsympRestricts O (S i) (T i)) :
    AsympRestricts O (∑ i, S i) (sigmaTensor T) := by
  obtain ⟨q, hq, hQSpec⟩ := exists_integral_scaling (controlledTensor (Classical.arbitrary V) S)
  have := (sum_restricts_sigma_of_integral (fun i x => by
    obtain ⟨m, hm⟩ := hQSpec fun v => (x v, i)
    exact ⟨m, by simpa [controlledTensor] using hm⟩) hT fun i => (h i).smul_left2 q).smul_left2 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem asymp_restricts_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : AsympRestricts O S (tensor2 (diagonalIndicator (A := Fin J) univ) T))
    (h' : AsympRestricts O S' (tensor2 (diagonalIndicator (A := Fin J') univ) T)) :
    AsympRestricts O (S + S') (tensor2 (diagonalIndicator (A := Fin (J + J')) univ) T) := by
  have hDataZ : ∀ {S : (∀ v, X v) → ℚ}, AsympRestricts O S (tensor2 (diagonalIndicator (A := Fin 0) univ) T) → S = 0 := fun h =>
    AsympRestricts.eq_zero_of_restricts_zero (by rwa [show tensor2 (diagonalIndicator (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | hIndexJ
  · rwa [hDataZ h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [hDataZ h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hFinValueNeZero : ∀ K, 0 < K → tensor2 (diagonalIndicator (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [tensor2, diagonalIndicator] using hy⟩
  have hs := sum_asymp_restricts_sigma_tensor (S := fun b => cond b S S')
    (T := fun b => tensor2 (diagonalIndicator (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(integral_diagonal _).tensor2 hT, hFinValueNeZero _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, hRSpec⟩ := sigma_eq_sum fun b => tensor2 (diagonalIndicator (A := Fin (cond b J J')) univ) T
  choose R' hR' hRadiusEq3 using fun b => IntRestricts.of_tensor_diagonal (hRSpec b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.trans_ratRestricts ((integral_diagonal _).tensor2 hT) ?_
  rw [hR, e]
  exact ((IntRestricts.sum2 fun p : (Σ b, Fin (cond b J J')) => hRadiusEq3 p.1 p.2).trans
    ((diagonal_le_of_card_le univ (by simp [Fintype.card_sigma])).tensor2 (IntRestricts.refl2 T))).upper_companion

end OrderDual

end AuxiliaryTheory
