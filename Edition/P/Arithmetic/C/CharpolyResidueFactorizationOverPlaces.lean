/- Reading edition
Builds a local basis adapted to the places above a given place and uses triangularity to
show the residue of a characteristic polynomial factors as a product over those places
with ramification exponents.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial

section CurveCells

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem one_le_order_of_mem_maximalIdeal (hM : OrderMul) (hR : memRingIffUpperTail) (P : Place5 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.order3 a := by
  by_contra h
  have h0 : 0 ≤ P.order3 a := by
    unfold Place5.order3
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.order3 a⁻¹ = 0 := by rw [P.valuation_order_inv hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem mem_maximalIdeal_pow_order (hM : OrderMul) (hR : memRingIffUpperTail) (P : Place5 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.idealOrder2 a := by
  have hNonzero : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := one_le_order_of_mem_maximalIdeal hM hR P ha ha0 hm
    have h2 : P.idealOrder2 a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold Place5.order3 at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem hNonzero hbdd
  exact h

private theorem Place5.exists_uniformizer6 (hM : OrderMul) (hA : upperTailAdd) (hR : memRingIffUpperTail) (P : Place5 k F) :
    ∃ π : F, P.order3 π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.order3 a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := one_le_order_of_mem_maximalIdeal hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.order3 x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, haSpec, haBound⟩ := Nat.find_spec hex
  have hFindGe : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [haSpec]; omega) (hno a)
    · exact h
  have hMaxIdealTail : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.OrderAtLeast3 (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := one_le_order_of_mem_maximalIdeal hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have haMem : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have haMemSq : (⟨a, haMem⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := mem_maximalIdeal_pow_order hM hR P haMem ha0
    have hn : P.idealOrder2 a = Nat.find hex := by
      have : P.order3 a = P.idealOrder2 a := by unfold Place5.order3; simp only [haMem, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right hFindGe h
  rw [pow_two] at haMemSq
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.OrderAtLeast3 (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.bounded_mul67 hM (hMaxIdealTail x hx) (hMaxIdealTail y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ haMemSq with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem not_upperTail_add_of_order_eq (hM : OrderMul) (hA : upperTailAdd) (P : Place5 k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.order3 a = r) (hb : P.OrderAtLeast3 (r + 1) b) : ¬P.OrderAtLeast3 (r + 1) (a + b) := by
  intro h
  have h' : P.OrderAtLeast3 (r + 1) (a + b - b) := P.bounded_sub8 hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end CurveCells

private theorem charpoly_eq_prod_of_triangular {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (hKeyInj2 : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key hKeyInj2
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

variable (F) in
private abbrev PointMultiIndex (S : Finset (Place5 k E)) : Type := Σ Q : S, Fin (Q.1.ramificationIndex F)

private theorem upperTail_algebraMap_mul_ramification (placeLift : orderPullbackRamification) {P : Place5 k F} {Q : Place5 k E} (hQ : Q.le_ack_five_factorial_add F = P)
    {n : ℤ} {d : F} (hd : P.OrderAtLeast3 n d) : Q.OrderAtLeast3 (Q.ramificationIndex F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases hdZero2 : d = 0
  · exact Or.inl (by simp [hdZero2])
  right
  rw [placeLift k F E Q d hdZero2, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [IsCurveFunctionField k F] in
private theorem exists_local_basis_elements (hM : OrderMul) (hA : upperTailAdd) (hR : memRingIffUpperTail) (hW : weakApproximation)
    (S : Finset (Place5 k E)) :
    ∃ w : PointMultiIndex F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i) := by
  have h : ∀ i : PointMultiIndex F S, ∃ g : E, g ≠ 0 ∧ i.1.1.order3 g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) g := by
    rintro ⟨⟨Q, hQMem⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.exists_uniformizer6 hM hA hR
    have hPiNe : π ≠ 0 := by
      intro h
      rw [h, Q.valuation_order_zero] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.ramificationIndex F : ℤ))
    have hgQ := hg Q hQMem
    simp only [↓reduceIte] at hgQ
    have hValPow : Q.order3 (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.order_pow18 hM hPiNe, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := not_upperTail_add_of_order_eq hM hA Q (pow_ne_zero _ hPiNe) hValPow hgQ
    rw [← hsplit] at hnot
    have hQProp4 : Q.OrderAtLeast3 (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr hValPow.ge) (Q.bounded_mono232 (by omega) hgQ)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases hQProp4 with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.order3 g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' hNonzero
      have := hg Q' hQ'
      simp only [hNonzero, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : Place5 k F} {S : Finset (Place5 k E)} {w : PointMultiIndex F S → E}

omit [IsCurveFunctionField k F] in
private theorem basisElement_upperTail_zero (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i)) (i : PointMultiIndex F S) (Q : Place5 k E)
    (hQ : Q ∈ S) : Q.OrderAtLeast3 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.bounded_mono232 (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [IsCurveFunctionField k F] in
private theorem coeff_eq_zero_of_high_order_combination (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i))
    (c : PointMultiIndex F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.ramificationIndex F)
    (h : Q.1.OrderAtLeast3 m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.ramificationIndex F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.ramificationIndex F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, hnSpec, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with hnDef
  set i0 : PointMultiIndex F S := ⟨Q, ⟨n, hnlt⟩⟩ with hMin11
  have hTailErase : Q.1.OrderAtLeast3 ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.bounded_sum27 hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have hNonzero : (j' : ℕ) ≠ n := fun h => hii (by rw [hMin11, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.order_const_mul hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have hQProp4 := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.bounded_mul67 hM (Q.1.ordGe_zero_algebraMap hC (c ⟨Q', j'⟩)) hQProp4
      rw [zero_add] at this
      exact Q.1.bounded_mono232 (by omega) this
  have hlead : Q.1.order3 (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.order_const_mul hM hC hnSpec, (hw i0).2.1]
  have hTailSum : Q.1.OrderAtLeast3 ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.bounded_mono232 (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at hTailSum
  exact not_upperTail_add_of_order_eq hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 hnSpec) (hw i0).1) hlead hTailErase hTailSum

private theorem residue_coeff_eq_zero_of_high_order (placeLift : orderPullbackRamification) (hV : subValUpperTailOne) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hS : ∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i))
    (b : PointMultiIndex F S → F) (hb : ∀ i, P.OrderAtLeast3 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.ramificationIndex F)
    (h : Q.1.OrderAtLeast3 m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.ramificationIndex F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine coeff_eq_zero_of_high_order_combination hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.bounded_sub8 hM hA h (Q.1.bounded_mono232 (by omega : (m : ℤ) ≤ Q.1.ramificationIndex F)
    (Q.1.bounded_sum27 hA _ _ _ fun i _ => ?_))
  have h1 := upperTail_algebraMap_mul_ramification placeLift ((hS Q.1).2 Q.2) (P.sub_val_upperTail hV (hb i))
  have h2 := basisElement_upperTail_zero hw i Q.1 Q.2
  have := Q.1.bounded_mul67 hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem coeffs_integral_of_integral_combination (placeLift : orderPullbackRamification) (hV : subValUpperTailOne) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hS : ∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i))
    {z : F} (hz : P.order3 z = 1) (a : PointMultiIndex F S → F)
    (ha : ∀ Q ∈ S, Q.OrderAtLeast3 0 (∑ i, algebraMap F E (a i) * w i)) (i : PointMultiIndex F S) :
    P.OrderAtLeast3 0 (a i) := by
  by_contra hneg
  let g : PointMultiIndex F S → ℤ := fun i => if a i = 0 then 0 else P.order3 (a i)
  obtain ⟨i0, -, hMin11⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (hMin11 i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have hgEq : g i0 = P.order3 (a i0) := by simp only [g, ha0, ↓reduceIte]
  have hzNe14 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hz
    omega
  set N := (-(g i0)).toNat with hNDef5
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : PointMultiIndex F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.OrderAtLeast3 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ hzNe14) h, P.order_pow18 hM hzNe14, hz]
      have := hMin11 i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.OrderAtLeast3 (Q.ramificationIndex F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have hTailPow : P.OrderAtLeast3 (N : ℤ) (z ^ N) := Or.inr (by rw [P.order_pow18 hM hzNe14, hz, mul_one])
    have h1 := upperTail_algebraMap_mul_ramification placeLift ((hS Q).2 hQ) hTailPow
    have := Q.bounded_mul67 hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.bounded_mono232 ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.ramificationIndex F)]
  have hValZero : P.val (b i0) = 0 :=
    residue_coeff_eq_zero_of_high_order placeLift hV hM hA hC hS hw b hb i0.1 (i0.1.1.ramificationIndex F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.OrderAtLeast3 1 (b i0) := by
    have := P.sub_val_upperTail hV (hb i0)
    rwa [hValZero, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ hzNe14] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ hzNe14) ha0, P.order_pow18 hM hzNe14, hz] at h
    omega

private theorem linearIndependent_local_basis (placeLift : orderPullbackRamification) (hV : subValUpperTailOne) (hM : OrderMul)
    (hA : upperTailAdd) (hC : orderConstZero) (hS : ∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i))
    {z : F} (hz : P.order3 z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra hNonzero
  have hzNe14 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_order_zero] at hz
    omega
  let a : PointMultiIndex F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.OrderAtLeast3 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := coeffs_integral_of_integral_combination placeLift hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero hzNe14 h
  · rw [P.valuation_order_inv hM hzNe14, hz] at h
    omega

private theorem charpoly_integral_and_residue_factorization (placeLift : orderPullbackRamification) (hV : subValUpperTailOne) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hR : memRingIffUpperTail) (hS : ∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.order3 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.OrderAtLeast3 (Q.ramificationIndex F) (w i))
    {z : F} (hz : P.order3 z = 1) (B : Module.Basis (PointMultiIndex F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.OrderAtLeast3 0 f) :
    (∀ i, P.OrderAtLeast3 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.ramificationIndex F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with hADef
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.OrderAtLeast3 0 (A i j) := by
    intro i j
    refine coeffs_integral_of_integral_combination placeLift hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.bounded_mul67 hM (hf Q hQ) (basisElement_upperTail_zero hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (PointMultiIndex F S) (PointMultiIndex F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have hMapEq : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.valuation_algebraMap_eq_one3 hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.val_mul50 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.valuation_algebraMap_eq_one3 hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.val_add16 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← hMapEq, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have hCharpolyDeg : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (PointMultiIndex F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (PointMultiIndex F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : PointMultiIndex F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine residue_coeff_eq_zero_of_high_order placeLift hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.ramificationIndex F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.bounded_mul67 hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have hDiagEntry : ∀ (Q : S) (l j : Fin (Q.1.ramificationIndex F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : PointMultiIndex F S := ⟨Q, l⟩
    let b : PointMultiIndex F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.OrderAtLeast3 0 (b r) := fun r => by
      refine P.bounded_sub8 hM hA (hAint r i) ?_
      split_ifs
      · exact P.ordGe_zero_algebraMap hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have hQProp4 : Q.1.OrderAtLeast3 ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.sub_val_upperTail hV (hf Q.1 Q.2)
      have h2 : Q.1.OrderAtLeast3 ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.bounded_mul67 hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := residue_coeff_eq_zero_of_high_order placeLift hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 hQProp4 j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have hLowerZero : ∀ (Q : S) (l j : Fin (Q.1.ramificationIndex F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := hDiagEntry Q l j hjl.le
    have hNonzero : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [hNonzero] using this
  have hdiag : ∀ i : PointMultiIndex F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := hDiagEntry Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.val_add16 hM hA hC hV (P.bounded_sub8 hM hA (hAint _ _) (P.ordGe_zero_algebraMap hC _))
      (P.ordGe_zero_algebraMap hC _), h0, P.valuation_algebraMap_eq_one3 hM hA hC hV, zero_add]
  let key : PointMultiIndex F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have hKeyInj2 : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have hTransposeZero : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply hLowerZero
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, charpoly_eq_prod_of_triangular _ key hKeyInj2 hTransposeZero]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.ramificationIndex F)

end Ext

theorem residue_charpoly_eq_prod_places : ExtensionSplittingStep := by
  intro hSR placeLift _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.exists_uniformizer6 hM hA hR
  obtain ⟨w, hw⟩ := exists_local_basis_elements (F := F) hM hA hR hW S
  have hli := linearIndependent_local_basis placeLift hV hM hA hC hS hw hz
  have hcard : Fintype.card (PointMultiIndex F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.ramificationIndex F)]
    exact hsum
  exact ⟨S, hS, charpoly_integral_and_residue_factorization placeLift hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end ArithmeticCore.ValuedFunctionFields
