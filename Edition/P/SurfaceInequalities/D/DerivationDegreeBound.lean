/- Reading edition
Collects facts on frame coordinates, section heights and place values, then bounds the
derivation divisor degree by a place count to prove the degree bound statement.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical


namespace canonicalPairingFacts

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [IsCurveFunctionField Ω F] in
theorem coordinate_ne_algebraMap (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrank_ne_zero (hC : FunctionFieldInputs) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.poleDegree Ω F X.x (coordinate_ne_algebraMap X)).1
  exact (Module.finrank_pos).ne'

theorem lowOrder_one_const_eq_zero (hC : FunctionFieldInputs) {t : Ω} (ht : t ≠ 0) : poleDivisor Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have hLowEq : ∀ P : Place5 Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.order3 (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.order_one13 hC.existence3
        · simpa using hC.valZero Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.order_one13 hC.existence3⟩
    rw [e, csInf_singleton]
  unfold poleDivisor Divisor2.ofFunctionOrZero
  simp only [hLowEq, neg_zero]
  ext P
  split_ifs <;> rfl

theorem neglog_sup_eq_min2 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : size2 (x ⊔ y) = min (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (neg_log_le_of_le hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (neg_log_le_of_le hy h)]

theorem finite_degree_steps_neglog_sup {t : Ω} (hMean3 : MeanValueAxioms L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', neg_log_zero]
      exact hasFiniteDegreeSteps_zero
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have hZeroNotMem : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (hMean3.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : NormalizedPlace L t => size2 ((insert x A).sup b.1)) =
          fun b => min (size2 (b.1 x)) (size2 (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => hZeroNotMem (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact neglog_sup_eq_min2 h1 h2
      rw [e]
      exact hMean3.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih hZeroNotMem)
  have e : (fun b : NormalizedPlace L t => size2 (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => size2 (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [IsCurveFunctionField Ω F] in
theorem height_smul_le (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : gaussSupNorm X n b q ≤ a) : gaussSupNorm X n b (c • q) ≤ b c * a := by
  unfold gaussSupNorm at hq ⊢
  have key : ∀ w z, IsGaussValuation2 b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.apply_smul]
  by_cases hBdd4 : BddAbove {s | ∃ w z, IsGaussValuation2 b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup hBdd4 ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, IsGaussValuation2 b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply hBdd4
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem integral_div_deriv_cube (hC : FunctionFieldInputs) (X : Frame Ω F) (P : Place5 Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.OrderAtLeast3 0 (q / X.D P.uniformizer5 ^ 3) := by
  have hz := P.order_uniformizer hC.valNeZero
  have hw := X.derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv P hz
  have hK := hC.valSub2 Ω F X P P.uniformizer5 hz
  by_cases hNumNeZero3 : q = 0
  · left
    simp [hNumNeZero3]
  right
  rw [P.order_div9 hC.existence3 hNumNeZero3 (pow_ne_zero 3 hw), P.order_pow18 hC.existence3 hw]
  have h := (hC.spaceMono Ω F (3 • X.K + 0) q).mp hq P
  rw [P.upperTail_iff_of_ne_zero hNumNeZero3] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem expand_zero_eq_val (hC : FunctionFieldInputs) (P : Place5 Ω F) (z : F) {f : F} (hf : P.OrderAtLeast3 0 f) :
    P.laurentCoeff z 0 f = P.val f := by
  unfold Place5.laurentCoeff
  rcases eq_or_ne f 0 with rfl | hfNeZero2
  · simp [Place5.valuation_order_zero, Place5.normalizedTail]
  have ho : 0 ≤ P.order3 f := (P.upperTail_iff_of_ne_zero hfNeZero2).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.order3 f) by omega, ↓reduceIte, show (0 - P.order3 f).toNat = 0 by omega]
    simp [Place5.normalizedTail, ← h]

theorem val_sum11 (hC : FunctionFieldInputs) (P : Place5 Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul
      (h a (Finset.mem_insert_self a s))
      (P.bounded_sum27 hC.dualSpan s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem val_ne_zero_of_order_zero (hC : FunctionFieldInputs) (P : Place5 Ω F) {f : F} (hf : f ≠ 0) (h0 : P.order3 f = 0) :
    P.val f ≠ 0 := by
  intro hWitness
  have h := P.sub_val_upperTail hC.valMul (Or.inr h0.ge)
  rw [hWitness, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem val_eq_zero_of_order_pos (hC : FunctionFieldInputs) (P : Place5 Ω F) {f : F} (h : 0 < P.order3 f) : P.val f = 0 :=
  P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem degree_le_derivation_count (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) {t : Ω} (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : IsDerivationDivisor L t E.X E.l E.k) (P : Place5 Ω F) :
    (E.k : ℝ) ≤ negativeFirstMoment L (fun q : E.l => q.1) t P := by
  have hC := k.saturated_of_lift_base
  have hMean3 := k.hMoment3 ht
  have hz := P.order_uniformizer hC.valNeZero
  have hPAux := P.uniformizer_ne_zero4 hC.valNeZero
  have hw := E.X.derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv P hz
  set w := E.X.D P.uniformizer5 with hwInv
  obtain ⟨b₀⟩ := k.nonempty_scaled_point ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have hUpperTail : ∀ q ∈ E.X.R 3 0, P.OrderAtLeast3 0 (q / w ^ 3) := fun q hq => integral_div_deriv_cube hC E.X P hq
  have hJointDiv : ∀ q : F, q ≠ 0 → P.order3 (q / w ^ 3) = P.order3 q - 3 * P.order3 w := by
    intro q hq
    rw [P.order_div9 hC.existence3 hq (pow_ne_zero 3 hw), P.order_pow18 hC.existence3 hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have hNonneg2 : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : NormalizedPlace L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : NormalizedPlace L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : Conjugation.differentialCoeff E.X 3 P.uniformizer5 P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold Conjugation.differentialCoeff
      rw [zpow_ofNat]
      exact expand_zero_eq_val hC P _ (hUpperTail s₀ hs₀)
    have hValScaled : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with hcDef
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [hcDef]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have hTermBound : gaussSupNorm E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := height_smul_le E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨coeffs, hCoeffsSpec, hsum⟩ := (hc b).2 (c • s₀) hcs hTermBound
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul
        (P.ordGe_zero_algebraMap hC.valZero c) (hUpperTail s₀ hs₀), P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, coeffs q * P.val (q / w ^ 3) := by
      have hScaledTail : ∀ q ∈ E.l, P.OrderAtLeast3 0 (coeffs q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.bounded_mul67 hC.existence3 (P.ordGe_zero_algebraMap hC.valZero (coeffs q)) (hUpperTail q (hR q hq))
      rw [hsum, Finset.sum_div, val_sum11 hC P _ _ hScaledTail]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul
        (P.ordGe_zero_algebraMap hC.valZero _) (hUpperTail q (hR q hq)), P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, hValScaled]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (coeffs q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (hCoeffsSpec q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have hLowEq : low (fun q : E.l => q.1) P = 3 * P.order3 w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have hWitness : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have hValZero : P.val (0 : F) = 0 := by simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0
    have hNumNeZero3 : q.1 ≠ 0 := fun e => hWitness (by rw [e, zero_div, hValZero])
    have hJointEq : P.order3 q.1 = 3 * P.order3 w := by
      have h0 : 0 ≤ P.order3 (q.1 / w ^ 3) :=
        (P.upperTail_iff_of_ne_zero (div_ne_zero hNumNeZero3 (pow_ne_zero 3 hw))).mp (hUpperTail q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.order3 (q.1 / w ^ 3) := fun h1 => hWitness (val_eq_zero_of_order_pos hC P h1)
      have := hJointDiv q.1 hNumNeZero3
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, hNumNeZero3, hJointEq⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.order3 (i.1 / w ^ 3) :=
      (P.upperTail_iff_of_ne_zero (div_ne_zero hi (pow_ne_zero 3 hw))).mp (hUpperTail i.1 (hR i.1 i.2))
    have := hJointDiv i.1 hi
    omega
  set v := P.uniformizer5 ^ low (fun q : E.l => q.1) P / w ^ 3 with hvDef2
  have hvNeZero : v ≠ 0 := div_ne_zero (zpow_ne_zero _ hPAux) (pow_ne_zero 3 hw)
  have hJointVZero : P.order3 v = 0 := by
    rw [hvDef2, P.order_div9 hC.existence3 (zpow_ne_zero _ hPAux) (pow_ne_zero 3 hw), P.order_zpow2 hC.existence3 hPAux,
      P.order_pow18 hC.existence3 hw, hz, hLowEq]
    push_cast
    ring
  have hValVNeZero : P.val v ≠ 0 := val_ne_zero_of_order_zero hC P hvNeZero hJointVZero
  have hWeightedMax : ∀ b : NormalizedPlace L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      localizationAt (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have hLowTail : P.OrderAtLeast3 0 (q.1 / P.uniformizer5 ^ low (fun q : E.l => q.1) P) := by
      by_cases hNumNeZero3 : q.1 = 0
      · left
        simp [hNumNeZero3]
      right
      have h0 : 0 ≤ P.order3 (q.1 / w ^ 3) :=
        (P.upperTail_iff_of_ne_zero (div_ne_zero hNumNeZero3 (pow_ne_zero 3 hw))).mp (hUpperTail q.1 (hR q.1 q.2))
      rw [P.order_div9 hC.existence3 hNumNeZero3 (zpow_ne_zero _ hPAux), P.order_zpow2 hC.existence3 hPAux, hz, hLowEq]
      have := hJointDiv q.1 hNumNeZero3
      omega
    have e : q.1 / w ^ 3 = q.1 / P.uniformizer5 ^ low (fun q : E.l => q.1) P * v := by
      rw [hvDef2]
      field_simp
    rw [e, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hLowTail (Or.inr hJointVZero.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.uniformizer5 ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have hDimSum : ∀ b : NormalizedPlace L t, size2 (localizationAt (fun q : E.l => q.1) P b.1) + size2 (b.1 (P.val v)) ≤
      E.k * size2 (max 1 (b.1 t)) - 3 * size2 (μ b) := by
    intro b
    have h1 := neg_log_le_of_le (hpos b) (hWeightedMax b)
    have hProdNeZero : localizationAt (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (hWeightedMax b)).ne'
    rw [neg_log_mul (left_ne_zero_of_mul hProdNeZero) (right_ne_zero_of_mul hProdNeZero),
      neg_log_mul (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), neg_log_pow, neg_log_pow, neg_log_inv] at h1
    push_cast at h1
    linarith
  have hA : IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (localizationAt (fun q : E.l => q.1) P b.1)) := finite_degree_steps_neglog_sup hMean3 _
  obtain ⟨hB, hProdSpec⟩ := hMean3.product _ hValVNeZero
  obtain ⟨hT, hTm, -⟩ := projectiveIndex.baseData15 L Ω t ht
  have hT' : IsAdmissiblePlaceFunction ((E.k : ℝ) • fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) :=
    hMean3.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : IsAdmissiblePlaceFunction ((3 : ℝ) • fun b : NormalizedPlace L t => size2 (μ b)) :=
    hMean3.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := hMean3.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := hMean3.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := hMean3.linear2.mono hMean3.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using hDimSum b
  have e1 := hMean3.linear2.add _ _ hA hB
  have e2 := hMean3.linear2.sub2 hMean3.both hT' hμ'
  have hScaleK := hMean3.linear2.smul (E.k : ℝ) _ hT
  have hScaleThree := hMean3.linear2.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, hScaleK, hScaleThree, hTm, hProdSpec] at hmono
  unfold negativeFirstMoment
  nlinarith

end canonicalPairingFacts

open canonicalPairingFacts in
theorem degree_bound_holds2 : canonicalPairingReduction := by
  intro k projectiveIndex hH
  unfold canonicalPairingFacts forAllIntersectionPairings ForAllValidExtensions
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨hEFirst, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have htNeZero : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have hLevelEq : localSelection (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = eval2 K t := by
    unfold eval2
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have hSaturated := (hB.saturated_of_lift_base F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [hLevelEq, lowOrder_one_const_eq_zero k.saturated_of_lift_base htNeZero, Divisor2.indexWeight] at hSaturated
  have hff : B (eval2 K t) (eval2 K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrank_ne_zero k.saturated_of_lift_base E.X
    simpa [h0] using hSaturated
  have hon := hB.saturated_of_lift_base F E.X.x rfl E.l (fun q : E.l => q.1) hEFirst
  have hBEq : ∀ D, B (c1_2 t K E) D = (1 / 3 : ℝ) * (B (localSelection (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (eval2 K t) D) := by
    intro D
    simp only [c1_2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.mul_le_of_pointwise_le (E.k : ℝ) (degree_le_derivation_count k projectiveIndex ht hg E hE.can) D hD
    rw [hBEq]
    linarith
  · rw [hB.symm, hBEq, hB.symm (eval2 K t) (eval2 K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, Divisor2.degree_zsmul, k.saturated_of_lift_base.degreeAdd Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
