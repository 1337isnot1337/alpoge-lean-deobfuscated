/- Reading edition
Combines canonical forms, finite support of log-norm and bound functions, and linearity of
finite sums to assemble the height inequalities into the uniform abc target.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry NumberField Module TopologicalSpace ArithmeticCore.V.SchemeSetting2 Variety2

namespace UniformAbcReduction

private theorem exists_scalar_top_form {k : Type} [Field k] (V : Variety2 k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {sample : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : sample ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • sample = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' sample h₀).1 hfin ω

private theorem log_sup_norm_finite_support (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : IndexSet F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem log_bound_finite_support (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : IndexSet F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [IndexSet.bound]; rw [h]; simp]
  exact Real.log_one

private theorem log_bound_nonneg (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
    (w : IndexSet F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem finsum_add_four {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem support_add_four_finite {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end UniformAbcReduction

open UniformAbcReduction in
theorem uniform_abc_reduction : UniformAbcReduction := by
  intro hPL hWBound hScale hCE hSB hHG hFamilyAux hCastEq hDFamily hEntropyB hP2 hSAux hBReal hProdNe k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, sample, hK⟩ := hCE k (toVariety3 V)
  obtain ⟨D', hDPrime3, hDPrimeBound, hDPrimeCompat⟩ := hDFamily k (toVariety3 V) D hD
  obtain ⟨A, hAProp, hEntropyEstimate⟩ := hEntropyB k V
  obtain ⟨lK, hlK⟩ := hWBound k (toVariety3 V) K
  obtain ⟨lD, hlD⟩ := hWBound k (toVariety3 V) D'
  obtain ⟨lA, hlA⟩ := hWBound k (toVariety3 V) A
  choose f hf using fun i => exists_scalar_top_form (toVariety3 V) (hCastEq k _) hK.1 (ω i)
  have hfDiv : ∀ i x, IsRegularAt2 x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    hSAux k V D K D' A sample a (f i) hK hDPrime3 hAProp (by rw [hf i]; exact hω i)
  have hExistsExceptional : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (toVariety3 V).RationalPoint2 F)
        (w : IndexSet F), P.pt ∉ Z → Real.log (w.norm (P.value2 (f i))) ≤
          lK F P w + lD F P w + a * lA F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, hDataZ, hb⟩ := hSB k (toVariety3 V) (Fin 3) ![K, D', A] ![lK, lD, lA]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [hlK, hlD, hlA]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change IsRegularAt2 x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact hfDiv i x)
    refine ⟨Z, M, hDataZ, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * lK F P w + ((1 : ℤ) : ℝ) * lD F P w + ((a : ℤ) : ℝ) * lA F P w + _ = _
    push_cast
    ring
  choose chosenSets multipliers3 hSizeBound19 hMs using hExistsExceptional
  obtain ⟨hStepLe, exceptSets, hJoint⟩ := hFamilyAux k (toVariety3 V)
  obtain ⟨blockTest, hBlock, hu⟩ := hStepLe ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.coordNeZero i) (V.coordNeZero 0) hi)
  obtain ⟨fieldExceptional, hFieldExc, hKs⟩ := exceptSets K
  obtain ⟨aExceptional, hAExc, hAs⟩ := exceptSets A
  obtain ⟨definesPlaneCurve, indexBound, hZBound, hB⟩ := hBReal k V D D' lD hD hDPrime3 hlD
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.chart2 b).1 ∧
      IsUnitAt2 (V := toVariety3 V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.covers2 x
    ⟨b, hb, hAProp b x hb⟩
  have hCoordMulEqn : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.coordNeZero 0
    have := V.coordNeZero b
    have := A.eqn_ne_zero x
    field_simp
  obtain ⟨ApproximationStatement, hgExceptional, hHGBound, hHGSmall, hH⟩ := hHG k (toVariety3 V) A lA (V.M + 1)
    (fun i => V.coord i / V.coord 0) hlA
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, hCoordMulEqn x b i]
      exact (localRing2 x).mul_mem ((V.mem_chart_iff2 b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [hCoordMulEqn x b b, div_self (V.coordNeZero b), one_mul]
      exact hu.inv2)
  obtain ⟨jointExceptional, hJointProper, hJointBound⟩ := hJoint {i // f i ≠ 0} chosenSets hSizeBound19
  obtain ⟨intExceptional, hIntExc, hProdBound7⟩ := hProdNe k (toVariety3 V) K A 1 (fun _ => D') ⟨sample, hK⟩ hEntropyEstimate
    (fun _ => hDPrimeBound) r ε hε
  obtain ⟨Z, hDataZ, hZAvoid⟩ := hJoint (Fin 7) ![intExceptional, jointExceptional, blockTest, fieldExceptional, aExceptional, definesPlaneCurve, ApproximationStatement]
    (by intro i; fin_cases i; exacts [hIntExc, hJointProper, hBlock, hFieldExc, hAExc, hZBound, hHGSmall])
  obtain ⟨C₁, hC₁⟩ := hProdBound7 lK lA (fun _ => lD) hlK hlA (fun _ => hlD)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, multipliers3 i : ℕ+) : ℕ) + Real.log (indexBound : ℕ)) +
    (a + ε) * hHGBound, hDataZ, ?_⟩
  intro F _ _ _ hr P hNotExc hPtProp y z hy hz
  have hnot : ∀ i, P.pt ∉ ![intExceptional, jointExceptional, blockTest, fieldExceptional, aExceptional, definesPlaneCurve, ApproximationStatement] i := fun i h => hNotExc (hZAvoid i h)
  obtain ⟨P', hPointEq3, hP'⟩ := hP2 k V F P
  have hNotInt : P'.pt ∉ intExceptional := hPointEq3 ▸ hnot 0
  have hNotJoint : P'.pt ∉ jointExceptional := hPointEq3 ▸ hnot 1
  have hNotBlock : P'.pt ∉ blockTest := hPointEq3 ▸ hnot 2
  have hPK : P'.pt ∉ fieldExceptional := hPointEq3 ▸ hnot 3
  have hNotMulRing : P'.pt ∉ aExceptional := hPointEq3 ▸ hnot 4
  have hNotPlane : P'.pt ∉ definesPlaneCurve := hPointEq3 ▸ hnot 5
  have hNotProf : P'.pt ∉ ApproximationStatement := hPointEq3 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.coordNeZero 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.coordNeZero 0)])
  obtain ⟨c', hc', hcEq⟩ := hP' (Fin (N + 1)) _ sample f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have hzNe : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.value2 (f i)) ≠ 0 := fun h => hzNe (by
    rw [hcEq]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have hValZero : P'.value2 0 = 0 := by simpa using P'.value_algebraMap_stalk 0
  have hFinrankPos : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have hFinrankMul : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := hScale k _ K lK hlK F P' fun h => hPK (hKs h)
  have hScaleInst := hScale k _ D' lD hlD F P' (by rw [hDPrimeCompat, hPointEq3]; exact hPtProp)
  have hsA := hScale k _ A lA hlA F P' fun h => hNotMulRing (hAs h)
  have hLogBoundLe : ∀ (w : IndexSet F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (multipliers3 j)) ≤ Real.log (w.bound (∏ i, multipliers3 i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ multipliers3 (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (multipliers3 j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, multipliers3 i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have hLogSupLe : ∀ w : IndexSet F, Real.log (⨆ i, w.norm (P'.value2 (f i))) ≤
      lK F P' w + lD F P' w + a * lA F P' w + Real.log (w.bound (∏ i, multipliers3 i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.value2 (f i)) = ⨆ j, w.norm (P'.value2 (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have hValNe : P'.value2 (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.value2 (f j) = 0
      have hle : w.norm (P'.value2 (f j)) ≤ w.norm (P'.value2 (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.value2 (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => hValNe (by rw [h, hValZero])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => hNotJoint (hJointBound ⟨i, hfi⟩ h)).trans
      (by linarith [hLogBoundLe w ⟨i, hfi⟩])
  have hsN := log_bound_finite_support hPL (F := F) (∏ i, multipliers3 i)
  have e1 : Height.logHeight z = ∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (P'.value2 (f i))) := by
    rw [hcEq, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (P'.value2 (f i))) ≤ ∑ᶠ w, lK F P' w +
      ∑ᶠ w, lD F P' w + a * ∑ᶠ w, lA F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, multipliers3 i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, multipliers3 i), ← finsum_add_four (a : ℝ) hsK hScaleInst hsA hsN]
    exact finsum_le_finsum (log_sup_norm_finite_support hPL fun i => P'.value2 (f i))
      (support_add_four_finite _ hsK hScaleInst hsA hsN) hLogSupLe
  obtain ⟨badPrimes, hBadPrimes⟩ := hB F P' c hNotPlane hc
  let T : Finset (IndexSet F) :=
    Finset.univ.image Sum.inl ∪ badPrimes.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have hSumEq : ∑ w ∈ T, w.logNorm2 = ∑ v ∈ badPrimes.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.truncatedCount2 D y =
      (∑ v ∈ badPrimes.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [SmoothProjModel.truncatedCount2, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ badPrimes
  have hIndicatorBound : ∀ w, lD F P' w ≤ (T : Set (IndexSet F)).indicator (lD F P') w +
      Real.log (w.bound indexBound) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [log_bound_nonneg hPL w indexBound]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine hBadPrimes w fun hwMem => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, badPrimes.mem_toFinset.2 hwMem, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have hSuppFinite : (Function.support ((T : Set (IndexSet F)).indicator (lD F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have hHeightEstimate := log_bound_finite_support hPL (F := F) indexBound
  have hFinsumLe : ∑ᶠ w, lD F P' w ≤ ∑ w ∈ T, lD F P' w + 2 * finrank ℚ F * Real.log (indexBound : ℕ) := by
    rw [← (hPL F).2.2.2.1 indexBound, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib hSuppFinite hHeightEstimate]
    exact finsum_le_finsum hScaleInst ((hSuppFinite.union hHeightEstimate).subset (Function.support_add _ _)) hIndicatorBound
  have hMainBound : (∑ᶠ w, lK F P' w) / finrank k F + (∑ w ∈ T, lD F P' w - ∑ w ∈ T, w.logNorm2) /
      finrank k F ≤ relLogDiscriminant k F + ε * ((∑ᶠ w, lA F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' hNotInt T fun _ => 0
  have hAvgLogHeightLe : (∑ᶠ w, lA F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + hHGBound := by
    have h := (abs_le.1 (hH F P' hNotProf).2).2
    unfold LocalHeight2.height2 at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold relLogDiscriminant at hMainBound
  rw [htc, e1, ← hSumEq]
  have key : (∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (P'.value2 (f i)))) / finrank k F ≤
      (∑ᶠ w, lK F P' w) / finrank k F + (∑ w ∈ T, lD F P' w) / finrank k F +
        a * ((∑ᶠ w, lA F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, multipliers3 i : ℕ+) : ℕ) + Real.log (indexBound : ℕ)) := by
    rw [div_le_iff₀ hFinrankPos, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hFinrankPos.ne',
      div_mul_cancel₀ _ hFinrankPos.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ hFinrankPos.ne']
    rw [hFinrankMul] at e2 hFinsumLe
    nlinarith
  have hScaledAvgLe : (a + ε) * ((∑ᶠ w, lA F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * hHGBound := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hAvgLogHeightLe (by positivity)
  rw [sub_div] at hMainBound
  linarith

end ArithmeticCore.Complete2
