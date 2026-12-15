/- Reading edition
Uses local equations and finite support of logarithmic unit values to transfer an atlas
inequality to a height bound retaining its prescribed error term.
-/

module
public import P.Arithmetic.I.IdealSheafHeightBoundFacts
public import P.Arithmetic.M.MaximizingAtlasChartExistence
public import P.Arithmetic.U.UniformAtlasWeilFunctionError
public import P.Arithmetic.C.CommonExceptionalClosedSubset
public import P.Arithmetic.C.CanonicalDivisorFromCoordinateWedge
public import P.Arithmetic.S.SectionLowerBoundForLocalEquationSums
public import P.Arithmetic.T.TruncatedLocalHeightErrorTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.IdealAtlasToHeightTransfer
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2
open ArithmeticCore.Complete2.AtlasMainInequalityReduction (exists_equivalent_closed_lattice local_equation_sum_lower_bound truncated_height_sum_le exists_isMaximizingPair2 exists_smul_wedge_of_canonical)

theorem isUnitAt_of_isEquationOn_not_mem_support2 {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2} {U : V.X.affineOpens}
    {f : V.K} (hf : D.IsEquationOn2 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.support2) : IsUnitAt2 x f := by
  have hu : IsUnitAt2 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqn_ne_zero x)] at h

theorem finite_support_neg_log_norm_value (hL : ProductFormulaProperties) {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt2 P.pt (f i))
    (c : IndexSet F → Fin (q + 1)) : (fun w : IndexSet F ↦ -Real.log (w.norm (P.value2 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.value_ne_zero_iff_isUnitAt).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem finite_bddAbove (hL : ProductFormulaProperties) (hFiniteAtlas2 : FiniteAtlasExistence) (hBigDivisor2 : BigDivisorIsBigBy) (hTraceSelect : DualBasisAndAlgebraicRelations)
    (hKaehlerRank2 : KaehlerRankEqDim) (hDetPairing2 : DetPairingExists) (hAdjoinBounded2 : AdjoinBoundedValues) (hLocalWeil : Complete2.LocalWeilEquationBound)
    (hGenericProper : GenericProperClosedFacts) (hIdealSupport : IdealSupportAndGenerators) (hEstimateAux14 : IdealSheafHeightBounds.LocalWeilEquationBound) {G₀ : ℕ → ℕ}
    (hAtlasBound3 : AtlasCoordinateBound G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : IdealSheafHeightBounds.AtlasHeightInequality e err)
    (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.IsCanonical2) (hA : A.IsBig2)
    (hYW : ∀ i, IsLogCanonicalWithIdeal (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (lK2 hLocPair8 : V.LocalHeight2) (logHeightTerm logError3 : Fin p → V.LocalHeight2), K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 →
        (∀ i, IsWeilFunction2 (Y i) (logHeightTerm i)) → (∀ i, IsWeilFunction2 (W i) (logError3 i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
              lK2.height2 P + (∑ w : T, ((c (j w) : ℝ) * logHeightTerm (j w) F P w - logError3 (j w) F P w - w.1.logNorm2)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * hLocPair8.height2 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := hBigDivisor2 k V A hA
  let chartPair : Bool → V.Divisor2 := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, hAtlas, heq⟩ := hFiniteAtlas2 k V Bool chartPair
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_smul_wedge_of_canonical hKaehlerRank2 hTraceSelect hDetPairing2 K hK 𝒜.τ 𝒜.independent
  choose sz hAtomCount2 using (hTraceSelect k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose sizeBound18 hI hI0 hLocalBound16 using fun o ↦ exists_finset_for_field_stabilizer hIdealSupport 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := exists_uniform_upper_bound sizeBound18
  obtain ⟨g₁, hg₁⟩ := exists_uniform_upper_bound fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := exists_uniform_upper_bound fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := exists_uniform_upper_bound fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := exists_uniform_upper_bound fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨coeffBound, hNumDenBound⟩ := exists_uniform_upper_bound fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, hCeilBound⟩ := exists_uniform_upper_bound fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + coeffBound + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have hAtlasSize : 𝒜.Size2 g := ⟨by omega, fun i j ↦ algOfSize_mono34 (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (hAtomCount2 _)⟩
  have hPhiSize : AlgOfSize2 g 𝒜.τ φ := algOfSize_mono34 (by omega) (hAtomCount2 φ)
  have hSizeOk2 : ∀ b i, AlgOfSize2 g 𝒜.τ (f b i) := fun b i ↦ algOfSize_mono34 (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (hAtomCount2 _)
  have hSigmaSize : ∀ l, AlgOfSize2 g 𝒜.τ (σ l) := fun l ↦ algOfSize_mono34 (by have := hg₃ l; omega) (hAtomCount2 _)
  have hMLeG : m ≤ g := by omega
  have hInvLeEps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have hLocalEquations : ∀ o a, GeneratesIdealOn (I o) (𝒜.U a) (H o a) := fun o a ↦
    hLocalBound16 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, AlgOfSize2 g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact algOfSize_mono34 (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (hAtomCount2 _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact algOfSize_zero14 _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := hNumDenBound i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast hCeilBound i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, hZOneNeTop, hLatticeAux3⟩ := exists_equivalent_closed_lattice hGenericProper 𝒜 hAtlas (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) chartPair
  have hSupportNeTop : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (hIdealSupport k V (Y i)).1 (hYW i).1
    · exact (hIdealSupport k V (W i)).1 (hYW i).2.1
  let closedFamily : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, hZNeTop, hFamilyLeZ⟩ := (hGenericProper k V).2.2 _ closedFamily (by rintro (_ | o); exacts [hZOneNeTop, hSupportNeTop o])
  refine ⟨Z, hZNeTop, fun lK2 hLocPair8 logHeightTerm logError3 hLKMem hLAMem hYBound hLProductBound ↦ ?_⟩
  let N : ℕ+ := factorialPNat (G₀ g)
  obtain ⟨errorBoundK, hWeilErrorK⟩ := AtlasMainInequalityReduction.uniform_atlas_weil_function_error hL hLocalWeil 𝒜 K lK2 (f false) hLKMem (hf false) N
  obtain ⟨errorBoundA, hWeilErrorA⟩ := AtlasMainInequalityReduction.uniform_atlas_weil_function_error hL hLocalWeil 𝒜 A hLocPair8 (f true) hLAMem (hf true) N
  let localFunctions : Fin p ⊕ Fin p → V.LocalHeight2 := Sum.elim logHeightTerm logError3
  have hLocalWeil2 : ∀ o, IsWeilFunction2 (I o) (localFunctions o) := by
    rintro (i | i)
    exacts [hYBound i, hLProductBound i]
  choose boundIdx hLogBound52 using fun o ↦ uniform_atlas_weil_function_error hL hEstimateAux14 𝒜 (I o) (localFunctions o) (H o) (hLocalWeil2 o) (hLocalEquations o) N
  obtain ⟨N'', hSectionBound⟩ := local_equation_sum_lower_bound hL hAdjoinBounded2 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let commonBound : ℕ+ := errorBoundK * errorBoundA * ∏ o, boundIdx o
  let NT : ℕ+ := commonBound ^ (M₀ + 1)
  have hKDvd : errorBoundK ∣ commonBound := dvd_mul_of_dvd_left (dvd_mul_right errorBoundK errorBoundA) _
  have hADvd : errorBoundA ∣ commonBound := dvd_mul_of_dvd_left (dvd_mul_left errorBoundA errorBoundK) _
  have hFactorDvdCommon : ∀ o, boundIdx o ∣ commonBound := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have hCommonDvdNT : commonBound ∣ NT := dvd_pow_self commonBound (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hPtNotMem hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (closedFamily o : Set V.X) := fun o h ↦ hPtNotMem (hFamilyLeZ o h)
  obtain ⟨imported_bound_spec, hunit, hsupp, hPointEstimate⟩ := hLatticeAux3 F P (hoff none)
  have hOffSupport : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have hNormBound18 := (hAtlasBound3 g k V q s 𝒜 hAtlasSize F P imported_bound_spec).resolve_left
    (hPointEstimate _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ exists_isMaximizingPair2 𝒜 P ⟨0, imported_bound_spec 0⟩ w
  have hChartNormBound : ∀ (w : IndexSet F) l, w.norm (P.value2 (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ hNormBound18 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ hAtlasSize hφ hPhiSize
    (fun i ↦ ⟨hf false i, hSizeOk2 false i⟩) hσ hMLeG hSigmaSize (fun i ↦ ⟨hf true i, hSizeOk2 true i⟩) F P imported_bound_spec).resolve_left
    (hPointEstimate _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), hLocalEquations (.inl (j w)) (b w), hLocalEquations (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨localTerm, hLocalTermEq⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * logHeightTerm (j ⟨w, h⟩) F P w - logError3 (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * logHeightTerm (j ⟨w, h⟩) F P w - logError3 (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨localValA, hLocalValA⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value2 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.value2 (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value2 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.value2 (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have hWeightedSumEq : ∑ w : T, ((c (j w) : ℝ) * logHeightTerm (j w) F P w - logError3 (j w) F P w - w.1.logNorm2) =
      ∑ w ∈ T, (localTerm w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hLocalTermEq w w.2]
  have hLogSumEq : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.value2 (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.value2 (H (.inr (j w)) (b w) i))) - w.1.logNorm2) =
      ∑ w ∈ T, (localValA w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hLocalValA w w.2]
  have hLogBoundNonneg3 : ∀ w : IndexSet F, 0 ≤ Real.log (w.bound commonBound) := fun w ↦ Real.log_nonneg ((hL F).2.1 w commonBound 1).1
  have hLogBoundNT : ∀ w : IndexSet F, ((M₀ : ℝ) + 1) * Real.log (w.bound commonBound) = Real.log (w.bound NT) := fun w ↦ by
    rw [log_bound_pow hL w commonBound (M₀ + 1)]
    push_cast
    ring
  have hKErrorLe : ∀ w : IndexSet F, |lK2 F P w - -Real.log (w.norm (P.value2 (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((hWeilErrorK F P w (b w) (hb w).1 (hsupp false) (hChartNormBound w)).trans (log_bound_mono_of_dvd hL w hKDvd)).trans
        (log_bound_mono_of_dvd hL w hCommonDvdNT)
  have hAErrorLe : ∀ w : IndexSet F, |hLocPair8 F P w - -Real.log (w.norm (P.value2 (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((hWeilErrorA F P w (b w) (hb w).1 (hsupp true) (hChartNormBound w)).trans (log_bound_mono_of_dvd hL w hADvd)).trans
        (log_bound_mono_of_dvd hL w hCommonDvdNT)
  have hLocalTermLe : ∀ w ∈ T, localTerm w ≤ localValA w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [hLocalTermEq w hw, hLocalValA w hw, ← hLogBoundNT w]
    set i := j ⟨w, hw⟩
    have hY : |logHeightTerm i F P w + Real.log (⨆ l, w.norm (P.value2 (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (boundIdx (.inl i))) :=
      hLogBound52 (.inl i) F P w (b w) (hb w).1 (hOffSupport (.inl i)) (hChartNormBound w)
    have hW : |logError3 i F P w + Real.log (⨆ l, w.norm (P.value2 (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (boundIdx (.inr i))) :=
      hLogBound52 (.inr i) F P w (b w) (hb w).1 (hOffSupport (.inr i)) (hChartNormBound w)
    have hY' := (le_abs_self _).trans (hY.trans (log_bound_mono_of_dvd hL w (hFactorDvdCommon (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (log_bound_mono_of_dvd hL w (hFactorDvdCommon (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have hWeightedYLe := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound commonBound) ≤ M₀ * Real.log (w.bound commonBound) :=
      mul_le_mul_of_nonneg_right (hcM i) (hLogBoundNonneg3 w)
    nlinarith
  have hfK := finite_support_neg_log_norm_value hL P (f false)
    (fun i ↦ isUnitAt_of_isEquationOn_not_mem_support2 (hf false i) (imported_bound_spec i) (hsupp false)) b
  have hSectionEstimate := hSectionBound F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) hChartNormBound
  have hest := truncated_height_sum_le hL NT N'' (fun w ↦ lK2 F P w) (fun w ↦ hLocPair8 F P w)
    (fun w ↦ -Real.log (w.norm (P.value2 (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.value2 (f true (b w))))) localTerm localValA T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hInvLeEps hfK hSectionEstimate.1 hKErrorLe hAErrorLe hLocalTermLe
    (by rw [← hLogSumEq]; exact hineq) hSectionEstimate.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hFinrankMul : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hWeightedSumEq]
  unfold LocalHeight2.height2
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hFinrankMul] at hest
  linarith [hest]

end ArithmeticCore.Complete2.IdealSheafHeightBounds.IdealAtlasToHeightTransfer
