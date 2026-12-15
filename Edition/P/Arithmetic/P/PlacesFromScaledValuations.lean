/- Reading edition
Restricts a scaled valuation on Ω to a finite extension N of L(t), obtaining a place whose
order times a positive scale gives −log of the valuation, and shows restrictions agree
exactly for comparable valuations.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField
open scoped NNReal

namespace PlaceRestriction

theorem neg_log_nonneg_of_le_one2 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ size2 x := by
  simp only [size2, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem neg_log_neg_of_one_lt {x : ℝ≥0} (h : 1 < x) : size2 x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [size2]
  linarith

theorem lt_one_of_dim_pos {x : ℝ≥0} (h : 0 < size2 x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [size2] at h
  linarith

theorem eq_of_neg_log_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x = size2 y) : x = y := by
  simp only [size2, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem neg_log_zpow2 (x : ℝ≥0) (n : ℤ) : size2 (x ^ n) = n * size2 x := by
  simp only [size2, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem order_zero9 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F) : P.order3 0 = 0 := by
  unfold Place5.order3
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold Place5.idealOrder2
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem mem_of_mem_adjoin_parameter (N : FiniteIntermediateField L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem parameter_mem (N : FiniteIntermediateField L t) : t ∈ N.1 :=
  mem_of_mem_adjoin_parameter N (mem_adjoin_simple_self L t)

theorem sub_algebraMap_mem (N : FiniteIntermediateField L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (parameter_mem N) (mem_of_mem_adjoin_parameter N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem valuation_algebra_map_le_one13 (b : NormalizedPlace L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem dim_nonneg_of_dim_sub_pos (b : NormalizedPlace L t) (c : L) (h : 0 < size2 (b.1 (t - algebraMap L Ω c))) :
    0 ≤ size2 (b.1 t) := by
  apply neg_log_nonneg_of_le_one2
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (lt_one_of_dim_pos h).le (valuation_algebra_map_le_one13 b c)

theorem eq_of_sub_neg_log_pos (b : NormalizedPlace L t) {c c' : L} (h : 0 < size2 (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < size2 (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra hNonzero
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hNonzero))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (lt_one_of_dim_pos h) (lt_one_of_dim_pos h')
  exact h2.ne h1

theorem exists_mem_dim_neg (b : NormalizedPlace L t) (N : FiniteIntermediateField L t) : ∃ w ∈ N.1, size2 (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, parameter_mem N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (sub_algebraMap_mem N c), ?_⟩
    rw [map_inv₀, neg_log_inv, hc]
    norm_num

def restrictedPlace (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) : Place5 L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  algebraMapMem c := valuation_algebra_map_le_one13 b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := exists_mem_dim_neg b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (neg_log_nonneg_of_le_one2 hle).not_gt hlt

theorem mem_restrictFinitePlace_iff (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) (a : N.1) :
    a ∈ (restrictedPlace N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem isCurveFunctionField_of_level (cl : FunctionFieldInputs) (hb : FunctionFieldBase L t) (N : FiniteIntermediateField L t) : IsCurveFunctionField L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : IsCurveFunctionField L L⟮t⟯ := ⟨hb.baseClosed, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.auxA L L⟮t⟯ N.1

theorem dim_eq_order_mul_dim_uniformizer (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t) (a : N.1)
    (ha : a ≠ 0) : size2 (b.1 a) = (restrictedPlace N b).order3 a * size2 (b.1 (restrictedPlace N b).uniformizer5) := by
  set P := restrictedPlace N b
  have hWitness : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.order_uniformizer cl.valNeZero
  have hCoordNeZero3 := P.uniformizer_ne_zero4 cl.valNeZero
  set z := P.uniformizer5
  set n := P.order3 a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hCoordNeZero3)
  have hValZero : P.order3 u = 0 := by
    rw [hu, cl.existence3 L N.1 P _ _ ha (zpow_ne_zero _ hCoordNeZero3), P.order_zpow2 cl.existence3 hCoordNeZero3, hz]
    ring
  have hbu : size2 (b.1 u) = 0 := by
    have h1 : 0 ≤ size2 (b.1 u) := neg_log_nonneg_of_le_one2 ((mem_restrictFinitePlace_iff N b u).mp
      ((cl.hMemIff L N.1 P u).mpr ((P.upperTail_iff_of_ne_zero hu0).mpr hValZero.ge)))
    have h2 : 0 ≤ size2 (b.1 (u⁻¹ : N.1)) := neg_log_nonneg_of_le_one2 ((mem_restrictFinitePlace_iff N b u⁻¹).mp
      ((cl.hMemIff L N.1 P u⁻¹).mpr ((P.upperTail_iff_of_ne_zero (inv_ne_zero hu0)).mpr
        (by rw [P.valuation_order_inv cl.existence3 hu0, hValZero, neg_zero]))))
    rw [hWitness, map_inv₀, ← hWitness, neg_log_inv] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ hCoordNeZero3, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have hbzNeZero : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hCoordNeZero3)
  rw [hau, hWitness, map_mul, map_zpow₀, ← hWitness, ← hWitness, neg_log_mul hu1 (zpow_ne_zero _ hbzNeZero), hbu, neg_log_zpow2]
  ring

theorem dim_uniformizer_pos (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t) :
    0 < size2 (b.1 (restrictedPlace N b).uniformizer5) := by
  set P := restrictedPlace N b
  have hWitness : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.order_uniformizer cl.valNeZero
  have hCoordNeZero3 := P.uniformizer_ne_zero4 cl.valNeZero
  have hn : ¬P.OrderAtLeast3 0 P.uniformizer5⁻¹ := by
    rw [P.upperTail_iff_of_ne_zero (inv_ne_zero hCoordNeZero3), P.valuation_order_inv cl.existence3 hCoordNeZero3, hz]
    norm_num
  have hlt : 1 < b.1 (P.uniformizer5⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.hMemIff L N.1 P _).mp ((mem_restrictFinitePlace_iff N b _).mpr (not_lt.mp h)))
  have h := neg_log_neg_of_one_lt hlt
  rw [hWitness, map_inv₀, ← hWitness, neg_log_inv] at h
  linarith

theorem scaleParameter_eq_dim_uniformizer (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t) :
    b.positiveOrderInf N = size2 (b.1 (restrictedPlace N b).uniformizer5) := by
  have hpos := dim_uniformizer_pos cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (restrictedPlace N b).uniformizer5.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, neg_log_zero] at hs
    exact lt_irrefl _ hs
  have e : size2 (b.1 w) = _ := dim_eq_order_mul_dim_uniformizer cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (restrictedPlace N b).order3 ⟨w, hw⟩ := by
    by_contra h
    have : ((restrictedPlace N b).order3 ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have hOneLe : (1 : ℝ) ≤ (restrictedPlace N b).order3 ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem scaleParameter_pos (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t) : 0 < b.positiveOrderInf N := by
  rw [scaleParameter_eq_dim_uniformizer cl N b]
  exact dim_uniformizer_pos cl N b

theorem dim_eq_order_mul_scaleParameter (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t) (a : N.1) :
    size2 (b.1 a) = (restrictedPlace N b).order3 a * b.positiveOrderInf N := by
  rw [scaleParameter_eq_dim_uniformizer cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [order_zero9, neg_log_zero]
  · exact dim_eq_order_mul_dim_uniformizer cl N b a ha

theorem dim_pos_of_restrict_eq (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] {b b' : NormalizedPlace L t}
    (h : restrictedPlace N b = restrictedPlace N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < size2 (b.1 a)) :
    0 < size2 (b'.1 a) := by
  have e : size2 (b.1 a) = _ := dim_eq_order_mul_scaleParameter cl N b ⟨a, ha⟩
  have e' : size2 (b'.1 a) = _ := dim_eq_order_mul_scaleParameter cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := scaleParameter_pos cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((restrictedPlace N b).order3 ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (scaleParameter_pos cl N b')

theorem scaleParameter_eq_of_restrict_eq (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] {b b' : NormalizedPlace L t}
    (h : restrictedPlace N b = restrictedPlace N b') : b.positiveOrderInf N = b'.positiveOrderInf N := by
  obtain ⟨w, hw, hww, hNonzero⟩ : ∃ w ∈ N.1, size2 (b.1 w) = size2 (b'.1 w) ∧ size2 (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, parameter_mem N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := dim_nonneg_of_dim_sub_pos b c2 (dim_pos_of_restrict_eq cl N h.symm (sub_algebraMap_mem N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := dim_nonneg_of_dim_sub_pos b' c1 (dim_pos_of_restrict_eq cl N h (sub_algebraMap_mem N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := dim_pos_of_restrict_eq cl N h (sub_algebraMap_mem N c1) (by rw [h1]; norm_num)
      have hc := eq_of_sub_neg_log_pos b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, sub_algebraMap_mem N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : size2 (b.1 w) = _ := dim_eq_order_mul_scaleParameter cl N b ⟨w, hw⟩
  have e' : size2 (b'.1 w) = _ := dim_eq_order_mul_scaleParameter cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((restrictedPlace N b).order3 ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at hNonzero
    exact hNonzero rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem comparable_of_restrict_eq (cl : FunctionFieldInputs) (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] {b b' : NormalizedPlace L t}
    (h : restrictedPlace N b = restrictedPlace N b') : NormalizedPlace.MutuallyComparable N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : size2 (b.1 a) = _ := dim_eq_order_mul_scaleParameter cl N b ⟨a, ha⟩
    have e' : size2 (b'.1 a) = _ := dim_eq_order_mul_scaleParameter cl N b' ⟨a, ha⟩
    rw [← h, ← scaleParameter_eq_of_restrict_eq cl N h] at e'
    exact eq_of_neg_log_eq ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem restrict_eq_of_comparable (N : FiniteIntermediateField L t) [IsCurveFunctionField L N.1] {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    restrictedPlace N b = restrictedPlace N b' :=
  Place5.ext_of_valuation_subring_eq (ValuationSubring.ext _ _ fun a => by
    rw [mem_restrictFinitePlace_iff, mem_restrictFinitePlace_iff, h a a.2])

end PlaceRestriction

open PlaceRestriction in
theorem restriction_classifies_scaled_points : PlaceProjectionStep := by
  intro cl hE L Ω _ _ _ t hb N
  have := isCurveFunctionField_of_level cl hb N
  refine ⟨this, restrictedPlace N, ?_, fun b b' => ⟨comparable_of_restrict_eq cl N, restrict_eq_of_comparable N⟩, dim_eq_order_mul_scaleParameter cl N⟩
  intro P
  obtain ⟨b, hbEq⟩ := hE L Ω t hb N P
  exact ⟨b, Place5.ext_of_valuation_subring_eq (ValuationSubring.ext _ _ fun a => (mem_restrictFinitePlace_iff N b a).trans (hbEq a))⟩

end ArithmeticCore.ValuedFunctionFields
