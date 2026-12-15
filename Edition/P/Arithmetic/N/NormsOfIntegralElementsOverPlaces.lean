/- Reading edition
Shows an element integral at all places above a given place has norm of nonnegative order,
positive when the element vanishes at some place above, using integrality over the
valuation ring.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial IntermediateField

section CurveCells

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem order_eq_of_close (hM : OrderMul) (hA : upperTailAdd) (P : Place5 k F) {n : ℤ} {a b : F}
    (h : P.OrderAtLeast3 n (a - b)) (hb : b ≠ 0) (hValLt25 : P.order3 b < n) : a ≠ 0 ∧ P.order3 a = P.order3 b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.order_neg10 hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.OrderAtLeast3 (P.order3 b + 1) a := Or.inr (by omega)
    have h2 : P.OrderAtLeast3 (P.order3 b + 1) (a - b) := P.bounded_mono232 (by omega) h
    have h3 := P.bounded_sub8 hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.OrderAtLeast3 (P.order3 b) (a - b) := P.bounded_mono232 hValLt25.le h
    have h2 := hA k F P (P.order3 b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.upperTail_iff_of_ne_zero ha).mp h2

private theorem order_prod5 (hM : OrderMul) (P : Place5 k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.order3 (∏ i ∈ s, x i) = ∑ i ∈ s, P.order3 (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.order_one13 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem exists_local_uniformizer_unit_elsewhere (hM : OrderMul) (hA : upperTailAdd) (hP : existsUniformizer)
    (hW : weakApproximation) (S : Finset (Place5 k F)) (Q : Place5 k F) :
    ∃ π : F, π ≠ 0 ∧ Q.order3 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.order3 π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.uniformizer5 else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have hOrder := Q.order_uniformizer hP
  obtain ⟨hUniformizer9, hOrderEq⟩ := order_eq_of_close hM hA Q hQ (Q.uniformizer_ne_zero4 hP) (by omega)
  refine ⟨π, hUniformizer9, hOrderEq.trans hOrder, fun Q' hQ' hNonzero => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [hNonzero, ↓reduceIte] at h
  have h1 := Q'.order_one13 hM
  rw [(order_eq_of_close hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem valuationSubring_eq_of_le (hM : OrderMul) (hR : memRingIffUpperTail) (hP : existsUniformizer)
    (P : Place5 k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra hNonzero
  obtain ⟨a, hAMem, hANotMem⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hNonzero))
  have ha0 : a ≠ 0 := fun h => hANotMem (h ▸ P.R.zero_mem)
  have hValNeg : P.order3 a < 0 := by
    have h := (hR k F P a).not.mp hANotMem
    simp only [Place5.OrderAtLeast3, not_or, not_le] at h
    exact h.2
  have hValOne33 : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hP
  have hNeZero89 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.order3 x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have hPowMem : ∀ n : ℕ, P.uniformizer5 ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ hNeZero89) (by rw [P.order_pow18 hM hNeZero89, hValOne33]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.order3 a := ⟨(-P.order3 a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.uniformizer5 ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hNeZero89)
  have hValZero : P.order3 (a * P.uniformizer5 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ hNeZero89), P.order_pow18 hM hNeZero89, hValOne33]
    omega
  have hInvMem : (a * P.uniformizer5 ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.valuation_order_inv hM hu0, hValZero]; simp)
  have hPiInvMem : P.uniformizer5⁻¹ ∈ W := by
    have h : P.uniformizer5⁻¹ = a * P.uniformizer5 ^ m * (a * P.uniformizer5 ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem hAMem (hle (hPowMem _))) (hle hInvMem)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases hcNe9 : b = 0
  · rw [hcNe9]
    exact W.zero_mem
  by_cases hValNonneg3 : 0 ≤ P.order3 b
  · exact hle (hmem b hcNe9 hValNonneg3)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.order3 b := ⟨(-P.order3 b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.uniformizer5 ^ j ∈ P.R :=
    hmem _ (mul_ne_zero hcNe9 (pow_ne_zero _ hNeZero89))
      (by rw [hM k F P _ _ hcNe9 (pow_ne_zero _ hNeZero89), P.order_pow18 hM hNeZero89, hValOne33]; omega)
  have h : b = b * P.uniformizer5 ^ j * P.uniformizer5⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hNeZero89, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem hPiInvMem j)

end CurveCells

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

omit [IsCurveFunctionField k F] [IsCurveFunctionField k E] in
private theorem mem_ring_iff_algebraMap_mem {P : Place5 k F} {Q : Place5 k E} (hQ : Q.le_ack_five_factorial_add F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [IsCurveFunctionField k E] in
private theorem is_integral_of_mem_all_places_above (hM : OrderMul) (hR : memRingIffUpperTail) (hP : existsUniformizer)
    (P : Place5 k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have hNotIntegral : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, hLe, hVProp⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hNotIntegral
  have hAlgMapMemV : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply hLe
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : Place5 k E :=
    { R := V
      algebraMapMem := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact hAlgMapMemV _ (P.algebraMapMem c)
      ne_top := fun h => hVProp (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.le_ack_five_factorial_add F = P := by
    apply Place5.ext_of_valuation_subring_eq
    exact valuationSubring_eq_of_le hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (hAlgMapMemV a ha)) (comap_valuation_subring_ne_top Q)
  exact hVProp (hf Q hQ)

private theorem norm_order_nonneg_and_pos (hM : OrderMul) (hR : memRingIffUpperTail) (hP : existsUniformizer)
    (hSeparable10 : orderPullbackRamification) (P : Place5 k F) {f : E} (hNonzero65 : f ≠ 0)
    (hf : ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P → f ∈ Q.R) :
    0 ≤ P.order3 (Algebra.norm F f) ∧
      ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P → 0 < Q.order3 f → 0 < P.order3 (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := is_integral_of_mem_all_places_above hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have hMinpolyEq : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [hMinpolyEq, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF hNonzero65
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have hSignNeZero : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hValNorm2 : P.order3 (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.order3 c := by
    rw [hnorm, P.order_pow18 hM (mul_ne_zero hSignNeZero hc0), hM k F P _ _ hSignNeZero hc0,
      P.order_pow18 hM (neg_ne_zero.mpr one_ne_zero), P.order_neg_one hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have hOrderNonneg4 : 0 ≤ P.order3 c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [hValNorm2]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have hGMem : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (mem_ring_iff_algebraMap_mem hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have hValNonneg : 0 ≤ Q.order3 g := ((hR k E Q g).mp hGMem).resolve_left hg0
  have hCEq : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.order3 (algebraMap F E c) = Q.order3 f + Q.order3 g := by
    rw [hCEq, Q.order_neg10 hM, hM k E Q f g hNonzero65 hg0]
  have h2 : Q.order3 (algebraMap F E c) = (Q.ramificationIndex F : ℤ) * P.order3 c := by
    rw [hSeparable10 k F E Q c hc0, hQ]
  have hcpos : 0 < P.order3 c := by
    rcases hOrderNonneg4.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [hValNorm2]
  positivity

end Ext

theorem norm_integral_over_places : IntegralClosureExtensionStep := by
  intro hSR hSeparable10 _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have hValNormMul : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.order3 (Algebra.norm F (x * y)) =
      P.order3 (Algebra.norm F x) + P.order3 (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have hNormInv : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have hOrderNormZpow : ∀ (x : E) (n : ℤ), x ≠ 0 → P.order3 (Algebra.norm F (x ^ n)) =
      n * P.order3 (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) hNormInv, P.order_zpow2 hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.order3 g) → ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.order3 u = 0) → P.order3 (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (norm_order_nonneg_and_pos hM hR hP hSeparable10 P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (norm_order_nonneg_and_pos hM hR hP hSeparable10 P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.valuation_order_inv hM hu, h Q hQ]; rfl)).1
    rw [hNormInv, P.valuation_order_inv hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.order3 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.order3 π = 0 :=
    fun Q _ => exists_local_uniformizer_unit_elsewhere hM hA hP hW S Q
  choose! π hUniformizer9 hPiValue hPiSq using hπ
  have hUniformizers : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.order3 (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, hPiValue Q hQ]
    · exact hPiSq Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.order3 (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (norm_order_nonneg_and_pos hM hR hP hSeparable10 P (hUniformizer9 Q hQ)
      (hreg _ fun Q' hQ' => by rw [hUniformizers Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [hPiValue Q hQ]; norm_num)
    omega
  have hValNormEq : ∀ g : E, g ≠ 0 → P.order3 (Algebra.norm F g) =
      ∑ Q ∈ S, Q.order3 g * P.order3 (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.order3 g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (hUniformizer9 Q hQ)
    have hValWEq : ∀ Q' ∈ S, Q'.order3 w = Q'.order3 g := by
      intro Q' hQ'
      rw [hw, order_prod5 hM Q' S _ fun Q hQ => zpow_ne_zero _ (hUniformizer9 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.order_zpow2 hM (hUniformizer9 Q' hQ'), hPiValue Q' hQ', mul_one]
      · intro Q hQ hNonzero
        rw [Q'.order_zpow2 hM (hUniformizer9 Q hQ), hPiSq Q hQ Q' hQ' (Ne.symm hNonzero), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.order3 (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.valuation_order_inv hM hw0, hValWEq Q' hQ']
      ring
    have hNormSplit : P.order3 (Algebra.norm F g) = P.order3 (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [hNormSplit, hValNormMul _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      order_prod5 hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (hUniformizer9 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact hOrderNormZpow _ _ (hUniformizer9 Q hQ)
  set t : F := P.uniformizer5 with ht
  have hValOne33 : P.order3 t = 1 := P.order_uniformizer hP
  have hNeZero89 : t ≠ 0 := P.uniformizer_ne_zero4 hP
  have hValT : ∀ Q ∈ S, Q.order3 (algebraMap F E t) = Q.ramificationIndex F := by
    intro Q hQ
    rw [hSeparable10 k F E Q t hNeZero89, (hS Q).2 hQ, hValOne33, mul_one]
  have hPos : ∀ Q ∈ S, 0 < Q.ramificationIndex F := by
    intro Q hQ
    by_contra h0
    have hZero : Q.ramificationIndex F = 0 := by omega
    have hValNorm2 : Q.order3 (algebraMap F E t) = 0 := by rw [hValT Q hQ, hZero]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.valuation_order_inv hM ((_root_.map_ne_zero _).mpr hNeZero89), hValNorm2]; rfl
    have hP' := (hR k F P t⁻¹).1 ((mem_ring_iff_algebraMap_mem ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero hNeZero89 h
    · rw [P.valuation_order_inv hM hNeZero89, hValOne33] at h; omega
  have hNormVal := hValNormEq (algebraMap F E t) ((_root_.map_ne_zero _).mpr hNeZero89)
  rw [Algebra.norm_algebraMap, P.order_pow18 hM hNeZero89, hValOne33, mul_one] at hNormVal
  have hsum' : ∑ Q ∈ S, (Q.ramificationIndex F : ℤ) * (P.order3 (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.ramificationIndex F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, hNormVal]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [hValT Q hQ]
  have hc : ∀ Q ∈ S, P.order3 (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := hPos Q hQ; omega
    · omega
  rw [hValNormEq f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end ArithmeticCore.ValuedFunctionFields
