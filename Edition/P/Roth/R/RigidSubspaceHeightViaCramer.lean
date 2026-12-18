/- Reading edition
Proves admissible-absolute-value height preliminaries and a local bound for
selected row minors. For a nonzero wedge vector whose wedge constraint space
is its span, it constructs a Cramer representation from those minors.
Combining archimedean and nonarchimedean determinant bounds, and handling the
zero wedge separately, it bounds rigid subspace height by
4 ^ n * n * (listHeight2 L + n). Warning: hDetNeZero8 binds three different
facts, only one of them determinant nonvanishing; hNonneg binds an equality
with a single-coordinate vector, and hOneLeK bounds base8, not k.
-/

module
public import P.Roth.R.RigidSubspaceHeightViaDeterminants
public import P.Roth.W.WeightedAndUltrametricDeterminantBounds
public import P.Roth.E.ExceptionalSubspaceBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix Height Height.AdmissibleAbsValues

section Admissible

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem nonarch_sup_has_finite_mul_support2 {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [if_neg h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v hWitness => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply hWitness
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, if_neg hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le

private theorem mul_height_le_of_local_sup_bounds {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → F} {X : ι' → F}
    (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (hArch : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) hArch
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (nonarch_sup_has_finite_mul_support2 hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (nonarch_sup_has_finite_mul_support2 hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have hNonneg : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 hNonneg
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring

theorem mul_height_cons_one_zero (n : ℕ) : mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have hNonzero : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq hNonzero]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]

end Admissible

variable {K : Type} [Field K] [NumberField K]

theorem exists_cramer_representation_of_rigidity {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : wedgeConstraintSpace L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = selectedRowMinors L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => selectedRowMinors L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => selectedRowMinors L J.1
  have hmem : ∀ z, z ∈ wedgeConstraintSpace L ω ↔
      ∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ ω = 0 → selectedRowMinors L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hKerEq : LinearMap.ker F.mulVecLin = wedgeConstraintSpace L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hIndexJ
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEqOne : Module.finrank K (wedgeConstraintSpace L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hKerEq, hFinrankEqOne, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hSpanEqRangeF, hLinearIndependentCoe⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hLinearIndependentCoe
    rw [Subtype.range_coe, hSpanEqRangeF] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hSingleNotMemSpan⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hLinearIndependentCoe, by rw [Subtype.range_coe, hSpanEqRangeF]; exact hSingleNotMemSpan⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hDetNeZero8 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have hMulVecApply : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [hMulVecApply, Equiv.apply_symm_apply] at h1
    have hNonzero : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hNonzero] using h1
  have hVCoordEqDet : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [hMulVecApply, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hvNeZero2 : v ≠ 0 := fun h => hDetNeZero8 (by rw [← hVCoordEqDet, h, Pi.zero_apply])
  have hSpanDotZero : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hVMem : v ∈ wedgeConstraintSpace L ω := by
    rw [hmem]
    intro J hIndexJ
    apply hSpanDotZero
    rw [hSpanEqRangeF]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩, rfl⟩
  rw [hR] at hVMem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hVMem
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hvNeZero2 (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases heq3 : e i with _ | ⟨r, hr⟩
    · exact absurd heq3 hsome
    · obtain ⟨J, hIndexJ⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [heq3]
      exact hIndexJ.symm

theorem abs_selected_forms_wedge_le_prod_sup {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (selectedRowMinors L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (fixedCardSubsetEnumeration n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (fixedCardSubsetEnumeration n k I b).succ (by simp [M])
  have hDetNeZero8 : selectedRowMinors L J I = M.det := (Matrix.det_transpose _).symm
  rw [hDetNeZero8]
  rcases hC with rfl | ⟨rfl, hWitness⟩
  · have := determinant_min_product_bound K v k M (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact ultrametric_determinant_bound K v hWitness k M _ hM

private theorem affine_height_eq_log_mul_height_div_finrank {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    absoluteLogProjectiveHeight x = Real.log (mulHeight x) / Module.finrank ℚ K := by
  unfold absoluteLogProjectiveHeight
  rw [relative_log_height_eq_mul_height4 hx]

private theorem formHeight_nonneg3 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight2 l := by
  have hNonzero : (Fin.cons 1 l : Fin (n + 1) → K) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  unfold formHeight2
  rw [affine_height_eq_log_mul_height_div_finrank hNonzero]
  exact div_nonneg (Real.log_nonneg (one_le_mulHeight _)) (Nat.cast_nonneg _)

theorem rigid_subspace_height_statement : RigidSubspaceHeightBound3 := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := wedge2 (submoduleBasisVectors T) with hExpDef
  have hKLeN : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hOneLeK2 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hKLeN
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hSupNonneg : 0 ≤ listHeight2 L := Real.iSup_nonneg fun r => formHeight_nonneg3 (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (listHeight2 L + n) := by positivity
  unfold subspaceHeight
  rw [← hExpDef]
  by_cases hω : ω = 0
  · rw [hω]
    have hHouseZero : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (affine_height_le_log_of_integral_house_le le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hHouseZero]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, hNonneg, hCRelation, hc0, hc⟩ := exists_cramer_representation_of_rigidity hω hR
  choose J hIndexJ using hCRelation
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have hvNeZero2 : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← affine_height_smul_of_ne_zero hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have hXNeZero : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have hSupProdEq : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have hMulHeightProd : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (base8 scale7 : ℝ), 1 ≤ base8 → 0 ≤ scale7 →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (selectedRowMinors L J I) ≤
        base8 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ scale7 * ∏ i, β i) →
      ⨆ j, w (v j) ≤ scale7 * base8 ^ N * ⨆ I, w (X I) := by
    intro w base8 scale7 hOneLeK hFactorNonneg hfw hDetNeZero8
    have hOneLeSupY : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => base8 * ∏ a, ⨆ t, w (y (i, a) t)
    have hOneLeBeta : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le hOneLeK
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => hOneLeSupY (i, a)))
    have hZeroOneLeBeta : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (hOneLeBeta i)
      · rw [map_one]; exact hOneLeBeta i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hZeroOneLeBeta
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply hZeroOneLeBeta
          rw [hi, hNonneg]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (selectedRowMinors L (J i hi) j') := by rw [hIndexJ i hi]
            _ ≤ base8 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = base8 * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have hProdBetaEq : ∏ i, β i = base8 ^ N * ⨆ I, w (X I) := by
      rw [hSupProdEq, Fintype.prod_prod_type]
      show ∏ i, (base8 * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hScaledSupNonneg : 0 ≤ scale7 * base8 ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg hFactorNonneg (pow_nonneg (zero_le_one.trans hOneLeK) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) hScaledSupNonneg
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← hProdBetaEq]
    exact hDetNeZero8 _ β (fun i => zero_le_one.trans (hOneLeBeta i)) (hrows j)
  have hk! : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X := by
    refine mul_height_le_of_local_sup_bounds hXNeZero hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => abs_selected_forms_wedge_le_prod_sup L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := determinant_min_product_bound K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have hNonarchimedean := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => abs_selected_forms_wedge_le_prod_sup L J I w _ (Or.inr ⟨rfl, hNonarchimedean⟩))
        fun P β _ hP => by rw [one_mul]; exact ultrametric_determinant_bound K w hNonarchimedean N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have hLogMulHeightLe : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, hMulHeightProd, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have hLogMulHeightY : ∀ p, Real.log (mulHeight (y p)) = Module.finrank ℚ K * formHeight2 (ℓ p.1 p.2) := by
    intro p
    have h := affine_height_eq_log_mul_height_div_finrank (hy0 p)
    have h2 : formHeight2 (ℓ p.1 p.2) = absoluteLogProjectiveHeight (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ listHeight2 L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have hNonzero : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : formHeight2 (ℓ i a) = 0 := by
        simp only [ℓ, dif_pos hi]
        unfold formHeight2
        rw [affine_height_eq_log_mul_height_div_finrank hNonzero, mul_height_cons_one_zero, Real.log_one, zero_div]
      rw [h0]
      exact hSupNonneg
    · simp only [ℓ, dif_neg hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ (N * k : ℝ) * listHeight2 L := by
    calc ∑ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, listHeight2 L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * listHeight2 L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [hLogMulHeightY] at hLogMulHeightLe
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hLogMulHeightLe
  have hfin := log_factorial_mul_power_le hOneLeK2 hKLeN hN1 hN2 hSupNonneg
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [affine_height_eq_log_mul_height_div_finrank hvNeZero2, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, hLogMulHeightLe]

end ArithmeticCore.Roth2.Subspace2
