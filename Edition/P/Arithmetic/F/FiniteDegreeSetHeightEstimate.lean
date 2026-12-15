/- Reading edition
Combines an atlas inequality with geometric and local estimates to bound heights outside a
proper closed subset for a finite set of extension degrees.
-/

module
public import P.Arithmetic.M.MaximizingAtlasChartExistence
public import P.Arithmetic.U.UniformAtlasWeilFunctionError
public import P.Arithmetic.C.CommonExceptionalClosedSubset
public import P.Arithmetic.C.CanonicalDivisorFromCoordinateWedge
public import P.Arithmetic.S.SectionLowerBoundForLocalEquationSums
public import P.Arithmetic.T.TruncatedLocalHeightErrorTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

private theorem algOfSize_mono32 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_common_nat_bound {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_bound_le_of_dvd (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem isUnitAt_of_isEquationOn_not_mem_support {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2} {U : V.X.affineOpens}
    {f : V.K} (hf : D.IsEquationOn2 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.support2) : IsUnitAt2 x f := by
  have hu : IsUnitAt2 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqn_ne_zero x)] at h

private theorem finite_support_neg_log_unit_values (hL : ProductFormulaProperties) {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt2 P.pt (f i))
    (c : IndexSet F → Fin (q + 1)) : (fun w : IndexSet F => -Real.log (w.norm (P.value2 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.value_ne_zero_iff_isUnitAt).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem finite_bddAbove (hL : ProductFormulaProperties) (hApprox : FiniteAtlasExistence) (hGrowth3 : BigDivisorIsBigBy) (hDual3 : DualBasisAndAlgebraicRelations)
    (hLinearSolution : KaehlerRankEqDim) (formHeight2 : DetPairingExists) (hHeight6 : AdjoinBoundedValues) (hWeil : LocalWeilEquationBound)
    (hBase8 : GenericProperClosedFacts) {G₀ : ℕ → ℕ} (hIteratedEstimate : AtlasCoordinateBound G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : AtlasHeightInequality e err) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ)
    (D : Fin p → V.Divisor2) (hK : K.IsCanonical2) (hA : A.IsBig2) (hD : ∀ i, (D i).IsNormalCrossings2) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (lK2 lA2 : V.LocalHeight2) (onePlusLogAbsDiscriminant : Fin p → V.LocalHeight2), K.IsWeilFunction2 lK2 → A.IsWeilFunction2 lA2 →
        (∀ i, (D i).IsWeilFunction2 (onePlusLogAbsDiscriminant i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.RationalPoint2 F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
            lK2.height2 P + (∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * lA2.height2 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := hGrowth3 k V A hA
  let divisorFamily : Option (Option (Fin p)) → V.Divisor2 := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, hNonzero, heq⟩ := hApprox k V (Option (Option (Fin p))) divisorFamily
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_smul_wedge_of_canonical hLinearSolution hDual3 formHeight2 K hK 𝒜.τ 𝒜.independent
  choose sz hAtomCount2 using (hDual3 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := exists_common_nat_bound
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have hSize2 : 𝒜.Size2 g := ⟨by omega, fun i j => algOfSize_mono32 (hgb (.inl (i, j))) (hAtomCount2 _)⟩
  have hPhiSpec : AlgOfSize2 g 𝒜.τ φ := algOfSize_mono32 (by omega) (hAtomCount2 φ)
  have hFrameEstimate : ∀ o i, AlgOfSize2 g 𝒜.τ (f o i) := fun o i => algOfSize_mono32 (hgb (.inr (.inl (o, i)))) (hAtomCount2 _)
  have hSigmaAux5 : ∀ l, AlgOfSize2 g 𝒜.τ (σ l) := fun l => algOfSize_mono32 (hgb (.inr (.inr l))) (hAtomCount2 _)
  have hProductBound3 : m ≤ g := by omega
  have hEpsilonBound3 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, hDataZ, hZNonneg2⟩ := exists_equivalent_closed_lattice hBase8 𝒜 hNonzero (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) divisorFamily
  refine ⟨Z, hDataZ, fun lK2 lA2 onePlusLogAbsDiscriminant hLMem2 hlAux hLD => ?_⟩
  let N : ℕ+ := factorialPNat (G₀ g)
  obtain ⟨AlgebraicAnalyticRingCondition, hN3⟩ := uniform_atlas_weil_function_error hL hWeil 𝒜 K lK2 (f none) hLMem2 (hf none) N
  obtain ⟨levelCount, hControl⟩ := uniform_atlas_weil_function_error hL hWeil 𝒜 A lA2 (f (some none)) hlAux (hf (some none)) N
  choose IsGenericPair hND using fun i => uniform_atlas_weil_function_error hL hWeil 𝒜 (D i) (onePlusLogAbsDiscriminant i) (f (some (some i))) (hLD i)
    (hf (some (some i))) N
  obtain ⟨N'', hNPrime⟩ := local_equation_sum_lower_bound hL hHeight6 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let HasBoundedEqualityExpansion : ℕ+ := AlgebraicAnalyticRingCondition * levelCount * ∏ i, IsGenericPair i
  have hdAux2 : AlgebraicAnalyticRingCondition ∣ HasBoundedEqualityExpansion := dvd_mul_of_dvd_left (dvd_mul_right AlgebraicAnalyticRingCondition levelCount) _
  have hdBound : levelCount ∣ HasBoundedEqualityExpansion := dvd_mul_of_dvd_left (dvd_mul_left levelCount AlgebraicAnalyticRingCondition) _
  have hDLeMul : ∀ i, IsGenericPair i ∣ HasBoundedEqualityExpansion := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (HasBoundedEqualityExpansion : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hPCast hE T j => ?_⟩
  obtain ⟨imported_bound_spec, hunit, hsupp, hNotExceptional3⟩ := hZNonneg2 F P hPCast
  have hNormBound18 := (hIteratedEstimate g k V q s 𝒜 hSize2 F P imported_bound_spec).resolve_left
    (hNotExceptional3 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_isMaximizingPair2 𝒜 P ⟨0, imported_bound_spec 0⟩ w
  have hCoord : ∀ (w : IndexSet F) j, w.norm (P.value2 (𝒜.t (c w) j)) ≤ w.bound N := fun w => hNormBound18 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ hSize2 hφ hPhiSpec
    (fun i => ⟨hf none i, hFrameEstimate none i⟩) hσ hProductBound3 hSigmaAux5 (fun i => ⟨hf (some none) i, hFrameEstimate (some none) i⟩) F P imported_bound_spec).resolve_left
    (hNotExceptional3 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), hFrameEstimate _ _⟩)
  obtain ⟨hBasic2, hLogT⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T), u w = onePlusLogAbsDiscriminant (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then onePlusLogAbsDiscriminant (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨hUSpec3, hTControl⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.value2 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.value2 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have hSumD : ∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2) = ∑ w ∈ T, (hBasic2 w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hLogT w w.2]
  have hSum16 : ∑ w : T, (-Real.log (w.1.norm (P.value2 (f (some (some (j w))) (c w)))) - w.1.logNorm2) =
      ∑ w ∈ T, (hUSpec3 w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hTControl w w.2]
  have hKBound5 : ∀ w : IndexSet F, |lK2 F P w - -Real.log (w.norm (P.value2 (f none (c w))))| ≤ Real.log (w.bound HasBoundedEqualityExpansion) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (hN3 F P w (c w) (hc w).1 (hsupp none) (hCoord w)).trans (log_bound_le_of_dvd hL w hdAux2)
  have hAStep : ∀ w : IndexSet F, |lA2 F P w - -Real.log (w.norm (P.value2 (f (some none) (c w))))| ≤
      Real.log (w.bound HasBoundedEqualityExpansion) := fun w => by
    rw [sub_neg_eq_add]
    exact (hControl F P w (c w) (hc w).1 (hsupp (some none)) (hCoord w)).trans (log_bound_le_of_dvd hL w hdBound)
  have hDBound6 : ∀ w ∈ T, hBasic2 w ≤ hUSpec3 w + Real.log (w.bound HasBoundedEqualityExpansion) := fun w hw => by
    rw [hLogT w hw, hTControl w hw]
    have h₁ := (le_abs_self _).trans
      (hND (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (hCoord w))
    have h₂ := log_bound_le_of_dvd hL w (hDLeMul (j ⟨w, hw⟩))
    linarith
  have hfK := finite_support_neg_log_unit_values hL P (f none)
    (fun i => isUnitAt_of_isEquationOn_not_mem_support (hf none i) (imported_bound_spec i) (hsupp none)) c
  have hLow4 := hNPrime F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) hCoord
  have hest := truncated_height_sum_le hL HasBoundedEqualityExpansion N'' (fun w => lK2 F P w) (fun w => lA2 F P w)
    (fun w => -Real.log (w.norm (P.value2 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.value2 (f (some none) (c w))))) hBasic2 hUSpec3 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hEpsilonBound3 hfK hLow4.1 hKBound5 hAStep hDBound6
    (by rw [← hSum16]; exact hineq) hLow4.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hdeg : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hSumD] at ⊢
  unfold LocalHeight2.height2
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hdeg] at hest
  linarith [hest]

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
