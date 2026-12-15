/- Reading edition
Proves that coordinatewise bounds by an exponential multiple shift the logarithm of the
capped maximum by at most that exponent, and uses it to assemble a lattice bound.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

theorem log_max_le_add_of_le_exp_mul {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have hMaxSupPos : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' hMaxSupPos.ne', Real.log_exp]; ring

theorem lattice_bound_holds : CoordinateHeightReduction3 := by
  intro hPlaces hAux2 hConstBound d s
  obtain ⟨constBound, hConstNonneg, hCB⟩ := hConstBound d s
  refine ⟨constBound + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, hSFirst, hSSecond⟩ := hCB F hd b hP
  obtain ⟨P⟩ := hPlaces.exists_primes_under_ker_containing_and_avoiding F
  obtain ⟨hSupportFin, hSumSpec⟩ := hPlaces.not_dvd_different_of_not_mem F P
  have hValNonneg : 0 ≤ logAbsDiscriminant2 F := (hPlaces.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, hSupportedE⟩ :=
    (hPlaces.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have hbSupported : ∀ i, IsInBaseField E (b i) := fun i => hSupportedE _ (by simp)
  have huSupported : ∀ i, IsInBaseField E (u a i) := fun i => hSupportedE _ (by simp)
  obtain ⟨T, hT⟩ := hPlaces.ext E
  obtain ⟨belowMap⟩ := hPlaces.below F E T hFE
  obtain ⟨-, huSumFirst, huSumSecond⟩ := hPlaces.sum E T (Fin s) (u a) huSupported
  obtain ⟨-, hbSumFirst, hbSumSecond⟩ := hPlaces.sum E T (Fin s) b hbSupported
  simp only [Ext.total_layout_size_le] at huSumSecond hbSumSecond
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.ramificationIndex l + (↑S : Set (FinitePlace F)).indicator logAbsNorm l := ⟨_, fun l => rfl⟩
  have hPValNonneg : ∀ l, 0 ≤ P.ramificationIndex l := by
    intro l
    have hp := P.prime l
    have hpNe : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hLogNonneg10 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 hpNe
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ hLogNonneg10, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have hWeightNonneg : ∀ l, 0 ≤ logAbsNorm l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have hPhiNonneg : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (hPValNonneg l) (Set.indicator_nonneg (fun l _ => hWeightNonneg l) l)
  have hPhiSuppFin : (Function.support φ).Finite := by
    apply (hSupportFin.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have hPhiSumLe : ∑ᶠ l, φ l ≤ logAbsDiscriminant2 F + constBound * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib hSupportFin
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have hPullbackSuppFin : (Function.support fun w => belowMap.t w * φ (belowMap.fin w)).Finite := by
    refine (hPhiSuppFin.preimage' fun l _ => belowMap.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply log_max_le_add_of_le_exp_mul _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + belowMap.t w * φ (belowMap.fin w) := by
    intro w
    set l := belowMap.fin w with hl
    have hOneLeT : 1 ≤ belowMap.t w := belowMap.pos w
    have hFinAbove : IsCompatible6 (T.fin w) l := ⟨hT.fin w, belowMap.t w, by linarith, belowMap.finPow w⟩
    have hp := P.prime l
    have hpNe : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hLogNonneg10 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 hpNe
    have hpLtOne : l (P.p l) < 1 := P.lt l
    have hPiSize : l (P.π l) = Real.exp (-logAbsNorm l) := P.size l
    have hPiNeZero : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [hPiSize]; exact Real.exp_pos _)
    have hLogDiffEq : P.ramificationIndex l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold PrimeUniformizerData.ramificationIndex
      rw [map_div₀, Real.log_div (by rw [hPiSize]; exact (Real.exp_pos _).ne') hLogNonneg10.ne']
    have hFinAtPEq : T.fin w (P.p l : Qbar) = l (P.p l) ^ belowMap.t w := by
      rw [← belowMap.finPow w, up, map_natCast (algebraMap F Qbar)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have hbLeMaxSup : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have hPhiAux12 : φ l = P.ramificationIndex l + logAbsNorm l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [hPhiAux12]
      apply log_max_le_add_of_le_exp_mul _ _ _
        (mul_nonneg (by linarith) (add_nonneg (hPValNonneg l) (hWeightNonneg l)))
      intro i
      have hMFinAtW := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [hFinAtPEq]; exact Real.rpow_lt_one hLogNonneg10.le hpLtOne (by linarith))
      have hc := hMFinAtW.coord a i
      rw [AbsoluteValue.map_mul, hFinAtPEq] at hc
      have hExpMulPowEqOne : Real.exp (belowMap.t w * (P.ramificationIndex l + logAbsNorm l)) * l (P.p l) ^ belowMap.t w = 1 := by
        rw [Real.rpow_def_of_pos hLogNonneg10, ← Real.exp_add, hLogDiffEq, hPiSize, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (belowMap.t w * (P.ramificationIndex l + logAbsNorm l)) * (l (P.p l) ^ belowMap.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, hExpMulPowEqOne, one_mul]
        _ ≤ Real.exp (belowMap.t w * (P.ramificationIndex l + logAbsNorm l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbLeMaxSup i) (Real.exp_pos _).le
    · have hPhiAux12 : φ l = P.ramificationIndex l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [hPhiAux12]
      apply log_max_le_add_of_le_exp_mul _ _ _ (mul_nonneg (by linarith) (hPValNonneg l))
      intro i
      have hU := hAux2 F P s r b u η (T.fin w) l hP hM hFinAbove (hSSecond l hS (T.fin w) hFinAbove) a i
      rw [belowMap.finPow w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero hPiNeZero hpNe)
      have e2 : l (P.π l / P.p l) ^ belowMap.t w = Real.exp (belowMap.t w * P.ramificationIndex l) := by
        rw [Real.rpow_def_of_pos hpos, PrimeUniformizerData.ramificationIndex, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (belowMap.t w * P.ramificationIndex l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have hSumMultEqFinrank : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have hInfSumLe : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hSumMultEqFinrank]; ring
  have hFinSumLe : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, belowMap.t w * φ (belowMap.fin w) := by
    rw [← finsum_add_distrib hbSumFirst hPullbackSuppFin]
    exact finsum_le_finsum huSumFirst (Function.HasFiniteSupport.fun_add hbSumFirst hPullbackSuppFin) hfin
  have hg0 : 0 ≤ ∑ᶠ w, belowMap.t w * φ (belowMap.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [belowMap.pos w]) (hPhiNonneg _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hPhiTransfer := belowMap.finsum_fibre_eq_finrank_mul φ hPhiSuppFin
  have hScaledPhiSumLe := mul_le_mul_of_nonneg_left hPhiSumLe hDE.le
  have hg1 : ∑ᶠ w, belowMap.t w * φ (belowMap.fin w) ≤ (finrank ℚ E : ℝ) * (logAbsDiscriminant2 F + constBound * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (logAbsDiscriminant2 F + constBound * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg hConstNonneg hValNonneg]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
