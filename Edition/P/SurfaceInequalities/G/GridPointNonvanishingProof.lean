/- Reading edition
Establishes order inequalities for sections and branch polynomials at places, shows
sections are integral away from branch points, and deduces a nonvanishing determinant on
enough grid points.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical


namespace grid_point_count_holds

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs)
include hC

theorem bounded_mul67 {P : Place5 k F} {m n : ℤ} {a b : F} (ha : P.OrderAtLeast3 m a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.existence3 k F P a b h0 h1]
  omega

theorem ordGe_zero_algebraMap (P : Place5 k F) (c : k) : P.OrderAtLeast3 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.valZero k F P c h]

theorem upper_tail_zero_one (P : Place5 k F) : P.OrderAtLeast3 0 (1 : F) := by
  simpa using ordGe_zero_algebraMap hC P 1

omit hC [IsCurveFunctionField k F] in
theorem bounded_mono232 {P : Place5 k F} {m n : ℤ} {a : F} (h : P.OrderAtLeast3 n a) (hmn : m ≤ n) : P.OrderAtLeast3 m a :=
  h.imp id (fun h => le_trans hmn h)

theorem bounded_neg7 {P : Place5 k F} {n : ℤ} {a : F} (h : P.OrderAtLeast3 n a) : P.OrderAtLeast3 n (-a) := by
  have := bounded_mul67 hC (ordGe_zero_algebraMap hC P (-1 : k)) h
  simpa using this

theorem bounded_sub8 {P : Place5 k F} {n : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.dualSpan k F P n _ _ ha (bounded_neg7 hC hb)

theorem upper_tail_pow {P : Place5 k F} {n : ℤ} {a : F} (h : P.OrderAtLeast3 n a) (i : ℕ) :
    P.OrderAtLeast3 (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using upper_tail_zero_one hC P
  | succ i ih =>
    rw [pow_succ]
    convert bounded_mul67 hC ih h using 1
    push_cast; ring

theorem upper_tail_zero_prod2 {P : Place5 k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 0 (f i)) : P.OrderAtLeast3 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.OrderAtLeast3 0) (fun a b ha hb => by simpa using bounded_mul67 hC ha hb)
    (upper_tail_zero_one hC P) h

theorem bounded_sum27 {P : Place5 k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 n (f i)) : P.OrderAtLeast3 n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.OrderAtLeast3 n) (fun a b ha hb => hC.dualSpan k F P n a b ha hb) (Or.inl rfl) h

theorem val_eq_measure {P : Place5 k F} {a : F} {c : k} (h : P.OrderAtLeast3 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hWitness : P.val a = Classical.choose hex := by
    simp [Place5.val, hex]
  have hs := Classical.choose_spec hex
  rw [hWitness]
  by_contra hNonzero
  have h2 : P.OrderAtLeast3 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := bounded_sub8 hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply hNonzero
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.valZero k F P _ (sub_ne_zero.mpr (Ne.symm hNonzero))] at h2
    omega

theorem val_eq_zero_of_upper_tail_one {P : Place5 k F} {a : F} (h : P.OrderAtLeast3 1 a) : P.val a = 0 :=
  val_eq_measure hC (by simpa using h)

end Ord


section Approximation3

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : FunctionFieldInputs)
  (hV : Val.BoxEstimates) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : GoodReductionData X b)
include hC

omit [IsCurveFunctionField k K] in
theorem upperTail_neg_of_mem_R [IsCurveFunctionField k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place5 k K) :
    y.OrderAtLeast3 (-((w : ℤ) * X.K y)) φ := by
  have := (hC.spaceMono k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem upper_tail_denominator_pow (w : ℕ) (y : Place5 k K) (hy : y.OrderAtLeast3 0 X.x) :
    y.OrderAtLeast3 ((w : ℤ) * X.K y) (exists_conjugating X b ^ w) := by
  obtain ⟨-, -, -, -, hDecode2⟩ := hV.exists_order_set_card_eq_finrank k K X s b hb
  have h1 : y.OrderAtLeast3 1 (X.x - algebraMap k K (y.val X.x)) := hC.valMul k K y _ hy
  obtain ⟨-, -, hK, hValEq48, hValX⟩ := (hDecode2 y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, hi0⟩ := hc
    have hProdEq39 : exists_conjugating X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.OrderAtLeast3 (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [hi0, hK]; omega
    have hr : y.OrderAtLeast3 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply upper_tail_zero_prod2 hC
      intro i hi
      right
      rw [hValX (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans hi0.symm)))]
    have hd : y.OrderAtLeast3 (X.K y + 1) (exists_conjugating X b) := by
      rw [hProdEq39]; simpa using bounded_mul67 hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine bounded_mono232 (upper_tail_pow hC hd w) ?_
    nlinarith
  · have hd : y.OrderAtLeast3 0 (exists_conjugating X b) := by
      apply upper_tail_zero_prod2 hC
      intro i _
      right
      rw [hValX (b i) (fun h => hc ⟨i, h⟩)]
    rw [hValEq48 hc]
    simpa using upper_tail_pow hC hd w

theorem upper_tail_zero_mul_denominator_pow (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place5 k K) (hy : y.OrderAtLeast3 0 X.x) :
    y.OrderAtLeast3 0 (φ * exists_conjugating X b ^ w) := by
  simpa using bounded_mul67 hC (upperTail_neg_of_mem_R hC X hφ y) (upper_tail_denominator_pow hC hV X b hb w y hy)

theorem upperTail_zero_away_from_branch (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place5 k K) {c : k}
    (hy : y.OrderAtLeast3 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.OrderAtLeast3 0 φ := by
  obtain ⟨-, -, -, -, hDecode2⟩ := hV.exists_order_set_card_eq_finrank k K X s b hb
  obtain ⟨-, -, -, hValEq48, -⟩ := (hDecode2 y).2 c hy
  simpa [hValEq48 hc] using upperTail_neg_of_mem_R hC X hφ y

end Approximation3

section LocalCharacterization

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : FunctionFieldInputs)
  (hV : Val.BoxEstimates) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : GoodReductionData X b)
include hC hV hb

theorem vanishing_of_vanishing_on_generators (N₀ N w : ℕ) (hN₀ : indexWeight X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : Place5 k K, EnumeratesPlacesWithValues X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨hFirst, hfd, -, -, hDecode2⟩ := hV.exists_order_set_card_eq_finrank k K X s b hb
  have := hfd
  have : CharZero k := (‹IsCurveFunctionField k K›).charZero3
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * exists_conjugating X b ^ w with hψ
  have hTwo := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set secondIdx : Fin s := ⟨1, by omega⟩
  have hd : b secondIdx - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, secondIdx, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b secondIdx - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have hTraceZero : ∀ i, 1 ≤ i → i ≤ indexWeight X → translateWitt X (ψ ^ i) = 0 := by
    intro i hi1 hiLe
    obtain ⟨-, hValuationSpec5⟩ := hV.isolation k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 (ψ ^ i) := fun y hy => by
        simpa using upper_tail_pow hC (upper_tail_zero_mul_denominator_pow hC hV X b hb w hφ y hy) i
      rw [hV.growth6 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (hDecode2 y).2 _ hy
      have hGood : EnumeratesPlacesWithValues X b N y :=
        ⟨hy0, i0, secondIdx, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have hTail := h0 y hGood (by rw [hyv]; exact hl'.2)
      have hφ1 : y.OrderAtLeast3 1 φ := by
        have := hC.valMul k K y φ (upperTail_zero_away_from_branch hC hV X b hb w hφ y hy hl'.2)
        simpa [hTail] using this
      have hProdEq39 := upper_tail_denominator_pow hC hV X b hb w y hy0
      obtain ⟨-, -, -, hValEq48, -⟩ := (hDecode2 y).2 _ hy
      rw [hValEq48 hl'.2, mul_zero] at hProdEq39
      have hPsiTail : y.OrderAtLeast3 1 ψ := by simpa using bounded_mul67 hC hφ1 hProdEq39
      apply val_eq_zero_of_upper_tail_one hC
      refine bounded_mono232 (upper_tail_pow hC hPsiTail i) ?_
      omega
    · rw [Fintype.card_coe]
      have hCardLe : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := hValuationSpec5
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have hTracePow : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.isolation k K X s b hb w φ hφ i
    have hAevalTrace : aeval (AdjoinSimple.gen k X.x) (translateWitt X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← hAevalTrace, hTraceZero i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.normalization3 k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [hTracePow (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have hPsiZero : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at hPsiZero
  rcases mul_eq_zero.mp hPsiZero with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [exists_conjugating] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply hFirst
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end LocalCharacterization

end grid_point_count_holds

theorem grid_point_count_holds : ExtendedGridPointOfBoxEstimates := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, hDecode2⟩ := hV.exists_order_set_card_eq_finrank Qbar K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | EnumeratesPlacesWithValues X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : Place5 Qbar K |
          y.OrderAtLeast3 1 (X.x - algebraMap Qbar K (b i + ((l : ℕ) : Qbar) * (b j - b i)))} := by
      rintro Q ⟨hQMem, i, j, l, hl, hWitness⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.valMul Qbar K Q X.x hQMem
      rw [hWitness] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : Place5 Qbar K | EnumeratesPlacesWithValues X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → Qbar) := fun Q i => Q.1.val (f i)
    have hSpanTop : Submodule.span Qbar (Set.range v) = ⊤ := by
      by_contra hNonzero
      obtain ⟨ℓ, hℓ, hKerBot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr hNonzero) inferInstance
      let c : Fin r → Qbar := fun i => ℓ fun j => if i = j then 1 else 0
      have hEllSum : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [hEllSum u]
        simp [hc0]
      have hSumZero : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span Qbar (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [hKerBot, Submodule.mem_bot, hEllSum] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with hPhiEq4
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have hValZero : ∀ Q : Place5 Qbar K, EnumeratesPlacesWithValues X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.OrderAtLeast3 1 (X.x - algebraMap Qbar K (Q.val X.x)) := hC.valMul Qbar K Q X.x hQ.1
        have hsum : Q.OrderAtLeast3 1 (φ - algebraMap Qbar K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap Qbar K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap Qbar K (c i) * (f i - algebraMap Qbar K (Q.val (f i))) := by
            simp [hPhiEq4, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply grid_point_count_holds.bounded_sum27 hC
          intro i _
          have := grid_point_count_holds.bounded_mul67 hC (grid_point_count_holds.ordGe_zero_algebraMap hC Q (c i))
            (hC.valMul Qbar K Q (f i) (grid_point_count_holds.upperTail_zero_away_from_branch hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [grid_point_count_holds.val_eq_measure hC hsum]
        have := hSumZero ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have hBound := grid_point_count_holds.vanishing_of_vanishing_on_generators hC hV X b hb N₀ N w hN₀ hN hφ hValZero
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c hBound))
    obtain ⟨B, hBSub, hBSpan, hBLinInd⟩ := exists_linearIndependent Qbar (Set.range v)
    let β := Basis.mk hBLinInd (by rw [Subtype.range_coe, hBSpan, hSpanTop])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun Qbar (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => hBSub (e.symm j).2
    choose Q hQAux2 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent Qbar (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → Qbar) := by
        funext j i
        rw [← hQAux2 j]
        rfl
      rw [this]
      exact hBLinInd.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
