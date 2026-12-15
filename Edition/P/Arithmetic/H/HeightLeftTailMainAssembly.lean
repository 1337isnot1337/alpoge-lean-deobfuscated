/- Reading edition
Combines compactness, local data, evaluation data and local evaluation inputs into the
main left-tail height statement, using growth-parameter cases where integer cases receive
weight n + 2 and all others weight one.
-/

import P.Arithmetic.H.HeightBoundReductionChain
import P.Arithmetic.F.FinitePlaceCertificateBound
import P.Arithmetic.L.LogHeightFromLocalPlaceBounds
import P.Arithmetic.F.FinitePlaceLogCorrectionSupport

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

def integerWeight {K L : Type} {n M c s : ℕ} : LocalConditionIndex K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

theorem height_left_tail_of_components : FiniteFrameComparisonStep := by
  intro compactness hInduct evaluationData localEvaluation2 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hTau hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (LocalCondition Δ P) (standardIntegralElements Δ P ι m f) (standardSmallElements Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := height_bound_of_level_downward_closed Δ P ι m f localEvaluation2 hTau hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, hEval, -⟩ := localEvaluation2 k K Y Δ p m τ f P ι h τ₀ f₀ hTau hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (IsStandard Δ P)).biUnion fun c => (eventual_base_mem Δ P c).toFinset) with hUDef2
  have hU : ∀ u ∈ U, P.logJacobian2 u ≠ 0 := by
    intro u hu
    rw [hUDef2, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact hEval
    · exact log_jacobian_ne_zero_of_standard Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have hMemU : ∀ c ∈ s, ∀ u, IsStandard Δ P c → eventual_base_mem Δ P c = some u → u ∈ U := fun c hc u hWitness hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, hWitness⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ standardSmallElements Δ P c, O.valuation b < 1) → IsStandard Δ P c := by
    intro O c hB
    by_contra hWitness
    have := hB 1 (by simp [standardSmallElements, hWitness])
    simp at this
  set e := U.equivFin
  set upperUnit : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with hUEq11
  have hLogJacNe : ∀ β, P.logJacobian2 (upperUnit β) ≠ 0 := fun β => hU _ (e.symm β).2
  have hUnitNeZero : ∀ β i, upperUnit β i ≠ 0 := by
    intro β i h0
    apply hLogJacNe β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.logJacobian2 (upperUnit β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have hWitness := hvalid O c hB
    cases hfr : eventual_base_mem Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := eq_integer_of_base_none Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [standardSmallElements, hWitness, smallElements])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, hMemU c hc u hWitness hfr⟩, ?_⟩
      simp only [hUEq11, Equiv.symm_apply_apply]
      exact div_log_jacobian_pow_mem Δ P ι m f hWitness hfr hA hB i
  have hg : ∀ β, (ι (P.logJacobian2 (upperUnit β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (hLogJacNe β))
  choose coverSet2 rowDenom degreeBound28 hNB hCB using fun i => evaluationData K (Fin U.card)
    (fun β => (ι (P.logJacobian2 (upperUnit β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose chartIndex2 hChartUnit using Δ.proper
  have hf0NeZero : f 0 ≠ 0 := by
    intro h0
    apply hTau.2.1.1
    simp [power2, h0]
  set prodNB : ℕ := ∏ i, rowDenom i with hCoverBound
  have hProdNBPos : 0 < prodNB := Finset.prod_pos fun i _ => hNB i
  set tailComplementSum : ℝ := 1 + ∑ i, (degreeBound28 i : ℝ) with hDegZero
  have hBoxLeSum : ∀ i, (degreeBound28 i : ℝ) ≤ tailComplementSum := fun i => by
    have := Finset.single_le_sum (f := fun i => (degreeBound28 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have hOneLeSum : 1 ≤ tailComplementSum := by
    have : 0 ≤ ∑ i, (degreeBound28 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hTailPos : 0 < tailComplementSum := by linarith
  set L : ℕ := ∏ c ∈ s, integerWeight c with hL
  have hLPos2 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [integerWeight]
  set K1 : ℝ := m + Real.log tailComplementSum / Real.log 2 with hK1
  have hKOneNonneg3 : 0 ≤ K1 := by
    have := Real.log_nonneg hOneLeSum
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion coverSet2 ∪ s.biUnion (fun c => standardIntegralElements Δ P ι m f c ∪ standardSmallElements Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun idxPair3 : Fin Δ.count × Fin Δ.size => evalEquation Δ idxPair3.1 idxPair3.2) ∪
    Finset.univ.image (fun j => (evalEquation Δ j (chartIndex2 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.logJacobian2 (upperUnit β)), (ι (P.logJacobian2 (upperUnit β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (upperUnit β i)) ∪ Finset.univ.image (fun i => (ι (upperUnit β i))⁻¹)) with hGEq2
  refine ⟨U.card, upperUnit, G, Real.log tailComplementSum + K1 * Real.log L + Real.log prodNB, hLogJacNe, ?_⟩
  intro F _ _ _ z hG hk
  have hSetMemA : ∀ i, ∀ a ∈ coverSet2 i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have hAuxMem : ∀ c ∈ s, ∀ a ∈ standardIntegralElements Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have hPoleMem : ∀ c ∈ s, ∀ a ∈ standardSmallElements Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have hXMem : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have hXInvMem : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have hEqnMem : ∀ j l, evalEquation Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun idxPair3 : Fin Δ.count × Fin Δ.size => evalEquation Δ idxPair3.1 idxPair3.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (evalEquation Δ j (chartIndex2 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (evalEquation Δ j (chartIndex2 j))⁻¹) (Finset.mem_univ j))))))
  have hfMem : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hUnitMem : ∀ β, ∀ a ∈ ({ι (P.logJacobian2 (upperUnit β)), (ι (P.logJacobian2 (upperUnit β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (upperUnit β i)) ∪ Finset.univ.image (fun i => (ι (upperUnit β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have hJacMem : ∀ β, ι (P.logJacobian2 (upperUnit β)) ∈ z.A := fun β => hUnitMem β _ (by simp)
  have hJacInvMem : ∀ β, (ι (P.logJacobian2 (upperUnit β)))⁻¹ ∈ z.A := fun β => hUnitMem β _ (by simp)
  have mu : ∀ β i, ι (upperUnit β i) ∈ z.A := fun β i => hUnitMem β _ (by simp)
  have mu' : ∀ β i, (ι (upperUnit β i))⁻¹ ∈ z.A := fun β i => hUnitMem β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.logJacobian2 (upperUnit β))) with hJDef2
  set upperVals : Fin U.card → Fin P.n → F := fun β i => z.val (ι (upperUnit β i)) with hJacobianDef
  set conicParam : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with hParamDef
  have hJNe : ∀ β, J β ≠ 0 := fun β => val_ne_zero_of_inv_mem z (hJacMem β) (hJacInvMem β) ((map_ne_zero ι).2 (hLogJacNe β))
  have hUne : ∀ β i, upperVals β i ≠ 0 := fun β i => val_ne_zero_of_inv_mem z (mu β i) (mu' β i) ((map_ne_zero ι).2 (hUnitNeZero β i))
  have hf0Ne : z.val (f 0) ≠ 0 := val_ne_zero_of_inv_mem z (hfMem 0) mf' hf0NeZero
  have hParamNe : ∀ i, conicParam i ≠ 0 := fun i => val_ne_zero_of_inv_mem z (hXMem i) (hXInvMem i) (Y.x_ne i)
  have hEqnEval : ∀ j l, aeval conicParam (Δ.eqn j l) = z.val (evalEquation Δ j l) := fun j l =>
    ((aeval_mem_and_val_eq6 z hk Y.x hXMem (Δ.eqn j l)).2).symm
  have hEqnNonvanish : ∀ j, ∃ l, aeval conicParam (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨chartIndex2 j, by rw [hEqnEval]; exact val_ne_zero_of_inv_mem z (hEqnMem j (chartIndex2 j)) (mE' j) (hChartUnit j)⟩
  have hJPow : ∀ β, z.val ((ι (P.logJacobian2 (upperUnit β))) ^ m) = J β ^ m := fun β => val_pow_of_mem4 z (hJacMem β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose rowIndex3 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose basePlace2 hPlaceSpec3 using fun w : FinitePlace F => hInduct K F z w.1 (hna w)
  choose stdPoint hMemS10 hLocalMem2 hMemB9 using fun w => hs (basePlace2 w)
  have hValid : ∀ w, IsStandard Δ P (stdPoint w) := fun w => hvalid _ _ (hMemB9 w)
  set pickIndex2 : FinitePlace F → Fin U.card := fun w => if hfr : (eventual_base_mem Δ P (stdPoint w)).isSome then
    e ⟨(eventual_base_mem Δ P (stdPoint w)).get hfr, hMemU _ (hMemS10 w) _ (hValid w) (Option.some_get hfr).symm⟩ else rowIndex3 w with hSelectDef2
  have hLogTwoLe : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := one_lt_abs_norm_maximal_ideal3 w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have hLogNormNonneg : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (hLogTwoLe w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (pickIndex2 w))) -
    if ∃ i, w (upperVals (pickIndex2 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hTDef
  set linearApproach : FinitePlace F → ℝ := fun w =>
    if Δ.IsExceptionalPlace conicParam w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hSummandDef
  set exponentVector : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (prodNB : F)) with hLocalDef
  have hProdNBNe : (prodNB : F) ≠ 0 := by exact_mod_cast hProdNBPos.ne'
  have hProdPos : ∀ w : FinitePlace F, 0 < w (prodNB : F) := fun w => FinitePlace.pos_iff.2 hProdNBNe
  have hExpNonneg : ∀ w, 0 ≤ exponentVector w := fun w => by
    have h1 : Real.log (w (prodNB : F)) ≤ 0 := Real.log_nonpos (hProdPos w).le (finite_place_nat_cast_le_one17 w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg hKOneNonneg3 (hLogNormNonneg w)
      · exact le_rfl
    simp only [hLocalDef]
    linarith
  have hMaxBound : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (rowDenom i) * a (z.val (f i)) ≤ degreeBound28 i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (hSetMemA i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [hJPow, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log tailComplementSum := by
    intro v
    refine (log_sup_le_of_mul_le_mul_pow v.1 (fun i => z.val (f i)) hf0Ne one_pos hTailPos (v.pos_iff.2 (hJNe _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := hMaxBound v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (rowDenom i) := by
      rw [show v.1 (rowDenom i : F) = v (rowDenom i : F) from rfl, infinite_place_nat_cast10]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (rowDenom i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ degreeBound28 i * v.1 (J (aI v)) ^ m := h1
      _ ≤ tailComplementSum * v.1 (J (aI v)) ^ m := by gcongr; exact hBoxLeSum i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * linearApproach w + exponentVector w := by
    intro w
    have hLogJacobianLe : Real.log (w (J (pickIndex2 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [hTDef]
      split_ifs <;> linarith [hLogNormNonneg w]
    have hLinNonneg : 0 ≤ linearApproach w := by
      simp only [hSummandDef]
      split_ifs
      exacts [hLogNormNonneg w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (eventual_base_mem Δ P (stdPoint w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, eventual_base_mem Δ P (stdPoint w) = some u := Option.isSome_iff_exists.1 hfr
      have hGetEq : (eventual_base_mem Δ P (stdPoint w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have hSelectEq : upperUnit (pickIndex2 w) = u := by simp [hSelectDef2, hfr, hUEq11, hGetEq]
      have hAuxBound : ∀ a ∈ standardIntegralElements Δ P ι m f (stdPoint w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨hAuxMem _ (hMemS10 w) a ha, (hPlaceSpec3 w a (hAuxMem _ (hMemS10 w) a ha)).1.1 (hLocalMem2 w a ha)⟩
      have hPoleLt : ∀ b ∈ standardSmallElements Δ P (stdPoint w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨hPoleMem _ (hMemS10 w) b hb, (hPlaceSpec3 w b (hPoleMem _ (hMemS10 w) b hb)).2.1 (hMemB9 w b hb)⟩
      have hJacobianMem2 : ι (P.logJacobian2 u) ∈ z.A := hSelectEq ▸ hJacMem (pickIndex2 w)
      have hJacobianInvMem : (ι (P.logJacobian2 u))⁻¹ ∈ z.A := hSelectEq ▸ hJacInvMem (pickIndex2 w)
      have key := finite_place_log_bound_of_standard Δ P ι m f z w (stdPoint w) u (hValid w) hu hk hAuxBound hPoleLt hfMem hf0Ne hJacobianMem2 hJacobianInvMem hXMem hXInvMem hEqnMem
      have hT : T w = Real.log (w (z.val (ι (P.logJacobian2 u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [hTDef, hJDef2, hJacobianDef, hSelectEq]
      rw [hT]
      linarith [hExpNonneg w]
    · have hNone : eventual_base_mem Δ P (stdPoint w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := eq_integer_of_base_none Δ P hNone
      have hSelectEq : pickIndex2 w = rowIndex3 w := by simp [hSelectDef2, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ standardSmallElements Δ P (stdPoint w) := by
        have hWitness := hValid w
        rw [hn] at hWitness ⊢
        simp [standardSmallElements, smallElements, hWitness]
      have hnA := hPoleMem _ (hMemS10 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (hPlaceSpec3 w _ hnA).2.1 (hMemB9 w _ hnB)
      have hCast : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [hCast] at hn1
      have hLLt : w (L : F) < 1 := by
        have hmem : stdPoint w ∈ s := hMemS10 w
        have h2 : integerWeight (stdPoint w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (stdPoint w), integerWeight c : ℕ) : F) ≤ 1 := finite_place_nat_cast_le_one17 w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (stdPoint w), integerWeight c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have hfBound : ∀ i, w (prodNB : F) * w (z.val (f i)) ≤ tailComplementSum * w (J (rowIndex3 w)) ^ m := by
        intro i
        have h1 := hMaxBound w.1 (rowIndex3 w) (hbmax w) i
        have h2 : w (prodNB : F) ≤ w (rowDenom i : F) := by
          rw [hCoverBound, ← Finset.mul_prod_erase Finset.univ rowDenom (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := finite_place_nat_cast_le_one17 w (∏ j ∈ Finset.univ.erase i, rowDenom j)
          have h5 : 0 ≤ w (rowDenom i : F) := apply_nonneg w _
          calc w (rowDenom i : F) * w ((∏ j ∈ Finset.univ.erase i, rowDenom j : ℕ) : F) ≤ w (rowDenom i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (rowDenom i : F) := mul_one _
        have hfNonneg : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (rowIndex3 w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (prodNB : F) * w (z.val (f i)) ≤ w (rowDenom i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 hfNonneg
          _ ≤ degreeBound28 i * w (J (rowIndex3 w)) ^ m := h1
          _ ≤ tailComplementSum * w (J (rowIndex3 w)) ^ m := mul_le_mul_of_nonneg_right (hBoxLeSum i) h7
      have key := log_sup_le_of_mul_le_mul_pow w.1 (fun i => z.val (f i)) hf0Ne (hProdPos w) hTailPos (w.pos_iff.2 (hJNe _)) m hfBound
      have hLogSumLe6 : Real.log tailComplementSum ≤ Real.log tailComplementSum / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (hLogTwoLe w) (Real.log_nonneg hOneLeSum)
      have hExpEq : exponentVector w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (prodNB : F)) := by
        simp only [hLocalDef, hLLt, ↓reduceIte]
      rw [hSelectEq] at hLogJacobianLe
      have e1 : (m : ℝ) * (Real.log (w (J (rowIndex3 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left hLogJacobianLe hm0
      have e2 : 0 ≤ (m : ℝ) * linearApproach w := mul_nonneg hm0 hLinNonneg
      have hK1Split : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log tailComplementSum / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have hLogDiff : (m : ℝ) * (Real.log (w (J (rowIndex3 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (rowIndex3 w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have hLogSup : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log tailComplementSum + m * Real.log (w (J (rowIndex3 w))) - Real.log (w (prodNB : F)) := key
      rw [hExpEq]
      linarith
  have hTFinite : T.support.Finite := by
    rw [hTDef]
    convert finite_support_log_correction J upperVals hJNe hUne pickIndex2
  have hLinFinite : linearApproach.support.Finite := (exceptional_places_finite Δ conicParam hParamNe hEqnNonvanish).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [hSummandDef, hb, ↓reduceIte])
  have hIteFinite : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (finite_places_nat_lt_one (F := F) L hLPos2).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have hLogFinite : (fun w : FinitePlace F => -Real.log (w (prodNB : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport hProdNBNe).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (prodNB : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have hExponentSupportFinite : exponentVector.support.Finite := (hIteFinite.union hLogFinite).subset (Function.support_add _ _)
  have hMulTFinite : (fun w => (m : ℝ) * T w).support.Finite := hTFinite.subset (Function.support_mul_subset_right _ _)
  have hMulLinFinite : (fun w => (m : ℝ) * linearApproach w).support.Finite := hLinFinite.subset (Function.support_mul_subset_right _ _)
  have hCombinedSupportFinite : (fun w => (m : ℝ) * T w + m * linearApproach w).support.Finite :=
    (hMulTFinite.union hMulLinFinite).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * linearApproach w + exponentVector w).support.Finite :=
    (hCombinedSupportFinite.union hExponentSupportFinite).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => hf0Ne (congr_fun h0 0)
  refine ⟨aI, pickIndex2, (log_height_le_of_local_bounds hx _ _ hsupp hinf hfin).trans ?_⟩
  have hHeightEq : placeLogSum J upperVals aI pickIndex2 = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold placeLogSum
    rw [hTDef]
    try congr!
  have hbc : Δ.exceptionalPlaceLogSum conicParam = ∑ᶠ w, linearApproach w := by
    simp only [WeightedEquationSystem.exceptionalPlaceLogSum, hSummandDef, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * linearApproach w + exponentVector w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, linearApproach w + ∑ᶠ w, exponentVector w := by
    rw [finsum_add_distrib hCombinedSupportFinite hExponentSupportFinite, finsum_add_distrib hMulTFinite hMulLinFinite, mul_finsum, mul_finsum]
  have hProdFormula := sum_log_norm_le_log_nat (F := F) L hLPos2
  have hFinsumLe : ∑ᶠ w, exponentVector w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log prodNB := by
    simp only [hLocalDef]
    rw [finsum_add_distrib hIteFinite hLogFinite, finsum_neg_log_nat_eq prodNB hProdNBPos]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hProdFormula hKOneNonneg3
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfSum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log tailComplementSum) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log tailComplementSum * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, hInfSum, hHeightEq, hbc]
  have e1 : (Real.log tailComplementSum + K1 * Real.log L + Real.log prodNB) * finrank ℚ F =
      Real.log tailComplementSum * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log prodNB := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end ArithmeticCore.ImportedLogarithmicSpecialAck
