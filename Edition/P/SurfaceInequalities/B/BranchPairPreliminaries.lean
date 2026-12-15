/- Reading edition
Proves the preliminary facts on branch pairs, including that x − x′ vanishes to order one
exactly at ±r and a valuation criterion for the split ideal.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace BranchPlaceResidueFormula

section Place5

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs) (P : Place5 k F)
include hC

theorem ne_zero_and_order_zero_of_val_ne_zero {a : F} (ha : P.OrderAtLeast3 0 a) (hWitness : P.val a ≠ 0) : a ≠ 0 ∧ P.order3 a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hWitness ((P.val_eq_zero_iff hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.val_ne_zero_iff2 hC ha0 ha).mp hWitness⟩

theorem integral_mul {a a' : F} (ha : P.OrderAtLeast3 0 a) (ha' : P.OrderAtLeast3 0 a') : P.OrderAtLeast3 0 (a * a') := by
  simpa using P.bounded_mul67 hC.existence3 ha ha'

theorem val_linear_combination3 {x x' a1 a2 : F} (e : k) (hx : P.OrderAtLeast3 0 x) (hx' : P.OrderAtLeast3 0 x') (h1 : P.OrderAtLeast3 0 a1)
    (h2 : P.OrderAtLeast3 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.dualSpan k F P 0
  have g1 := integral_mul hC P hx h1
  have g2 := integral_mul hC P hx' h2
  have ge := P.ordGe_zero_algebraMap hC.valZero e
  rw [P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hA _ _ ge g1) g2,
    P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul ge g1,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul,
    P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hx h1,
    P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hx' h2]

theorem order_sub_conj_eq_ite {x x' : F} {r : k} (hx : P.OrderAtLeast3 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (hWitness : P.val x ≠ 0) (hsub : P.order3 (x - algebraMap k F (P.val x)) = 1) :
    P.order3 (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  obtain ⟨hx0, hxo⟩ := ne_zero_and_order_zero_of_val_ne_zero hC P hx hWitness
  have hSubAlgMapProp : ∀ s : k, P.OrderAtLeast3 0 (x - algebraMap k F s) := fun s =>
    P.bounded_sub8 hC.existence3 hC.dualSpan hx (P.ordGe_zero_algebraMap hC.valZero s)
  have hValSubEq : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.val_sub18 hC hx (P.ordGe_zero_algebraMap hC.valZero s),
      P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
  have hSubIteEq : ∀ s : k, P.order3 (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (ne_zero_and_order_zero_of_val_ne_zero hC P (hSubAlgMapProp s) (by rw [hValSubEq]; exact sub_ne_zero.mpr h)).2
  have hSubAlgMapNeZero : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := hSubIteEq s
      rw [ite_eq_left hs, h, P.valuation_order_zero] at h1
      exact absurd h1 (by norm_num)
    · exact (ne_zero_and_order_zero_of_val_ne_zero hC P (hSubAlgMapProp s) (by rw [hValSubEq]; exact sub_ne_zero.mpr hs)).1 h
  have hFactor45 : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hFactor45
    exact mul_ne_zero (hSubAlgMapNeZero r) (hSubAlgMapNeZero (-r)) hFactor45.symm
  have key := congrArg P.order3 hFactor45
  rw [hC.existence3 k F P _ _ hx0 hdiff, hC.existence3 k F P _ _ (hSubAlgMapNeZero r) (hSubAlgMapNeZero (-r)), hxo, hSubIteEq, hSubIteEq,
    zero_add] at key
  rw [key]
  have hrNeNeg : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) hrNeNeg
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem residue_formula (X : Frame k F) {x x' a : F} {s : k} (hx : P.OrderAtLeast3 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.order3 (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.OrderAtLeast3 0 a) :
    2 * s ^ 2 * X.residue4 P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have hzNeZero : z ≠ 0 := fun h => by
    rw [h, P.valuation_order_zero] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := ne_zero_and_order_zero_of_val_ne_zero hC P hx (by rw [hxs]; exact hs)
  have hw : P.OrderAtLeast3 0 (x + algebraMap k F s) := hC.dualSpan k F P 0 _ _ hx (P.ordGe_zero_algebraMap hC.valZero s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul hx (P.ordGe_zero_algebraMap hC.valZero s),
      P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := ne_zero_and_order_zero_of_val_ne_zero hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have hFactor45 : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, hFactor45]
    field_simp
  have hDivTermProp : P.OrderAtLeast3 (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.order3 a := (P.upperTail_iff_of_ne_zero ha0).mp ha
      rw [P.order_div9 hC.existence3 (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 hzNeZero) hw0),
        hC.existence3 k F P _ _ ha0 hD0, hC.existence3 k F P _ _ (mul_ne_zero hx0 hzNeZero) hw0,
        hC.existence3 k F P _ _ hx0 hzNeZero, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.basisBound k F X P z _ hsub hDivTermProp, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.order3 (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.existence3 k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.val_div5 hC ha (mul_ne_zero hx0 hw0) h2,
    P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hx hw, hxs, hwv]
  field_simp

end Place5

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : Place5 Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.OrderAtLeast3 0 a ∧ y'.OrderAtLeast3 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (hParMem2 : x ∈ O) (hXPrimeMem6 : x' ∈ O)
  (hWitness : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO hParMem2 hXPrimeMem6 hWitness

theorem val_eval_decomposition {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, hvLeft, hvMid, hvRight⟩ := hWitness
  constructor
  · rw [val_linear_combination3 hC y e (hO x hParMem2).1 (hO x' hXPrimeMem6).1 (hO a1 h1).1 (hO a2 h2).1, hv1, hvMid]
  · rw [val_linear_combination3 hC y' e (hO x hParMem2).2.1 (hO x' hXPrimeMem6).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, hvLeft, hvRight]
    ring

theorem val_sub_le_of_split (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := val_eval_decomposition hC b hO hParMem2 hXPrimeMem6 hWitness (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, ha1ValLeft, ha1ValRight⟩ := hO a1 h1
  obtain ⟨-, -, ha2ValLeft, ha2ValRight⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ ha1ValLeft ha1ValRight) (Valuation.map_add_le _ ha2ValLeft ha2ValRight)

theorem val_sum_sub_two_le (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := val_eval_decomposition hC b hO hParMem2 hXPrimeMem6 hWitness (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (val_sub_le_of_split hC b hO hParMem2 hXPrimeMem6 hWitness hsplit ‹_›) (by simp)

theorem mem_split_iff_val_add_le (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (hAddMem8 : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := val_sum_sub_two_le hC b hO hParMem2 hXPrimeMem6 hWitness hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := val_sum_sub_two_le hC b hO hParMem2 hXPrimeMem6 hWitness hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have hrSqNeZero : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), hAddMem8 _ h2 _ (hmul _ hParMem2 _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ hrSqNeZero]
    linear_combination -hk

end Ring

end BranchPlaceResidueFormula

open BranchPlaceResidueFormula in
theorem preliminaries_holds : BranchPlaceFormulaOfInputs := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.saturated_of_lift_base
  have : CharZero Ω := IsCurveFunctionField.charZero3 (F := F)
  have : CharZero L := hB.char
  have hFill : IsAdaptedModel X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨hCoord, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, hCoord7, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.other4 β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.exists_pow_eq2 c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have hbRPos : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have hbRLtOne : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have hbRSqLtR : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right hbRPos hbRLtOne
  have hParMem2 : M.par β ∈ M.CoordPolynomial β := (hpre.par β).1
  have hXPrimeMem6 : M.par (S.other4 β) ∈ M.CoordPolynomial β := M.local_ring_swap_eq β ▸ (hpre.par (S.other4 β)).1
  have hvx : M.v (S.other4 β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.other4 β).1) hc
    rw [Valuation.map_mul, hCoord7, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.IsAdmissibleScale b.1 β s := fun s hs =>
    ⟨hs ▸ hbRLtOne, fun _ => hvx ▸ hs ▸ hbRSqLtR⟩
  obtain ⟨y, ⟨hy, hyv⟩, hyUniq⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', hValNeg2⟩, hUnique4⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have hrNeNeg : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : Place5 Ω F, M.Over y'' β → ∀ a ∈ M.CoordPolynomial β, b.1 (y''.val a) ≤ 1 := by
    intro y'' hyMem42 a ha
    have h := (hFill.value β a ha).2 y'' hyMem42
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.valuation_algebra_map_le_one12 _)
  have hO : ∀ a ∈ M.CoordPolynomial β, y.OrderAtLeast3 0 a ∧ y'.OrderAtLeast3 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have hValProdSq : ∀ y'' : Place5 Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.other4 β)) = r ^ 2 := by
    intro y'' hyMem42
    rw [← y''.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hParMem2.1 y'' hyMem42) (hXPrimeMem6.1 y'' hyMem42), hc,
      y''.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
  have hWitness : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.other4 β)) = r ∧
      y'.val (M.par (S.other4 β)) = -r := by
    refine ⟨hyv, hValNeg2, ?_, ?_⟩
    · have h := hValProdSq y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := hValProdSq y' hy'
      rw [hValNeg2] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => hrNeNeg (hyv.symm.trans (h ▸ hValNeg2)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' hyMem42
    obtain ⟨hm, hsub⟩ := hCoord y'' hyMem42
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [order_sub_conj_eq_ite hC y'' (hParMem2.1 y'' hyMem42) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (hyUniq y'' ⟨hyMem42, h⟩)
        · exact Or.inr (hUnique4 y'' ⟨hyMem42, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr hValNeg2
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.valuation_algebra_map_eq_one15 (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact mem_split_iff_val_add_le hC b.1 hO hParMem2 hXPrimeMem6 hWitness hsplit (fun e he => M.algebraMap_mem_ring_of_le_one hC hpre.toIsReductionModel β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' hyMem42 a ha
    rw [GaussianRayAgreement.gen, ite_eq_left hβ]
    rcases hyMem42 with rfl | hyMem42
    · have h := residue_formula hC y'' X (hParMem2.1 y'' hy) hyv hr0 (by have := (hCoord y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at hyMem42
      subst hyMem42
      have h := residue_formula hC y'' X (hParMem2.1 y'' hy') hValNeg2 (neg_ne_zero.mpr hr0)
        (by have := (hCoord y'' hy').2; rwa [hValNeg2] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
