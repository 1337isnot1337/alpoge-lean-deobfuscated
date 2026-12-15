/- Reading edition
Relates binomial matrix action to the shifted residue vectors, and rewrites sums of
layered digit sums with decreasing weights as reindexed weighted sums lying in a flat
subcone.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.R.RationalApproximantToleranceEnlargement
public import P.ZeroEstimates.W.WeightedRationalApproximantSums
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.Zeta.S.ScaleParameterArithmeticPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.CarryTransformProbability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

theorem weighted_approximation_error_le {sc : InfiniteDepthScaling} {κ m : ℕ} (hm1 : 1 ≤ m) {q : CoordIndex2 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) a) (X : ∀ α, SampleDomain → ZMod (q α)) (hX : ∀ α, Uniform2 (X α))
    (wt : CoordIndex2 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (CoordIndex2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (hMG : (m : ℝ) ≤ sc.G)
    (hMeLeOne : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.ForMostGoodPrimes ((Fintype.card (CoordIndex2 κ m) + 1) * sc.e) fun P =>
      ∀ E' : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n), (∀ α, IsApproximateReduction τ' (E' α) (lift2 (X α))) →
        dist (w.A.restrictValue P (coneSum Finset.univ fun α => wt α • (J α).Y (X α)))
          (coneSum Finset.univ fun α => wt α • w.cone2 P sc.n a (E' α)) ≤
        20 * (Fintype.card (CoordIndex2 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (CoordIndex2 κ m) * (m * (sc.e + 4 * hKBound6 (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (CoordIndex2 κ m) with hNEq3
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.bounded2 P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.primeGe P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have hQRealPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hPrimeGeSevenReal : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.bounded2 P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ hQRealPos]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have hPrimeGeSevenReal : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
    have h1 := Real.log_le_log (by linarith) (sc.bounded2 P hP).2
    have h2 := sc.depthBound2
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hExistsJ : ∀ α, ∃ J' : w.RationalApproximantFamily sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * hKBound6 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toRationalApproximantFamily.of_radius_le w (J α).toBoundedStep (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using hExistsJ
  have hWeightBound := sc.ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction τ' E (lift2 (X α)) →
      dist (w.A.restrictValue P ((J α).Y (X α))) (w.cone2 P sc.n a E) ≤ sc.e + 4 * hKBound6 (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.hundred_le_T
  have hTBound := sc.threshold_le_half
  have he0 := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.power_bound.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (CoordIndex2 κ m)),
      w.PathApproximation (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := Setup2.PathApproximation.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact Setup2.PathApproximation.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.weighted_box_sum_path_approx Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => StructuralData.smul_mean_zero (wt α) (J α).toRationalApproximantFamily.toStructuralData (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) hMeLeOne he0 rfl
    (parameter_product_le_scale (by push_cast; linarith) hN' hOneLeM hMG hMeLeOne (by linarith) he0 he1 sc.lambdaLe)
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hWeightBound hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNEq3]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' hRenamed
    simp only [one_smul] at hs
    calc dist (w.A.restrictValue P (coneSum Finset.univ fun α => wt α • (J α).Y (X α)))
          (coneSum Finset.univ fun α => wt α • w.cone2 P sc.n a (E' α))
        ≤ dist (w.A.restrictValue P (coneSum Finset.univ fun α => wt α • (J α).Y (X α)))
            (coneSum Finset.univ fun α => w.A.restrictValue P (wt α • (J α).Y (X α))) +
          dist (coneSum Finset.univ fun α => w.A.restrictValue P (wt α • (J α).Y (X α)))
            (coneSum Finset.univ fun α => wt α • w.cone2 P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.restrictValue P (wt α • (J α).Y (X α))) (wt α • w.cone2 P sc.n a (E' α)) :=
          add_le_add hs (dist_finset_box_sum_le_sum_dist _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : CoordIndex2 κ m, (m : ℝ) * (sc.e + 4 * hKBound6 (2 * τ') sc.T) := by
          gcongr with α
          rw [reduceFiltration_smul, MetricCone.dist_smul_smul]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (hRenamed α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNEq3]
          push_cast
          ring

theorem binomialMatrix_eq_shiftedVector {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : CoordIndex2 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    binomialMatrix (b : ZMod M) (fun l => Z (k, l)) i = binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct, binomialShift]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl hlCond
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) hlCond
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem natSub_smul_eq_nnrealSub_smul {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem exists_set_in_fixed_polar_containing_evals {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E' : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ n)} (hRenamed : Uniform2 fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, FlatSubcone 𝒦 ∧ (∀ α, layeredDigitSum (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, InFixedPolar y :=
  exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate5 hRenamed) fun α =>
    ⟨(Cone.equivariant_polar_layered_digit_sum (w.sys P h7) ha).outputNode _ (nondegenerate_coord12 hRenamed α),
      (Cone.equivariant_polar_layered_digit_sum (w.sys P h7) ha).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_coord12 hRenamed α)⟩

theorem shifted_digitSum_mem_cone {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (b : ℤ)
    (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hRenamed : Uniform2 fun o α => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : FlatSubcone 𝒦)
    (hmem : ∀ α, layeredDigitSum (w.sys P h7) n a
      (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • layeredDigitSum (w.sys P h7) n a
      (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have hBinomialEval : ∀ (k : Fin κ) (i : Fin (m + 1)),
      layeredDigitSum (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => binomialMatrix (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • layeredDigitSum (w.sys P h7) n a
        (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have hFunEq : (fun o => binomialMatrix (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact binomialMatrix_eq_shiftedVector b (fun β => E β o) k i
    rw [hFunEq, natSub_smul_eq_nnrealSub_smul i a]
    exact Cone.layeredDigitSum_smul (w.sys P h7) ha _ ((nondegenerate_family_iff.1 hRenamed).1 (k, i))
  calc (coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = coneSum Finset.univ fun k : Fin κ => coneSum Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • layeredDigitSum (w.sys P h7) n a
            (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine finsetBoxSum_congr fun k _ => ?_
        simp only [nodeShellPoint, finiteShellPoint, Cone.coneSum2]
        exact finsetBoxSum_congr fun i _ => hBinomialEval k i
    _ = _ := by
        have hKApply := hK.finsetBoxSum_prod (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • layeredDigitSum (w.sys P h7) n a
            (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact hKApply.symm

theorem boxSum_reindex_rev_eq {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hENondeg : ∀ α, Uniform2 (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : FlatSubcone 𝒦)
    (hmem : ∀ α : CoordIndex2 κ m, layeredDigitSum (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      layeredDigitSum (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : CoordIndex2 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    layeredDigitSum (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with huDef
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have hBinomialEval : ∀ (k : Fin κ) (i : Fin (m + 1)),
      layeredDigitSum (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [huDef, Fin.rev_rev]
    rw [natSub_smul_eq_nnrealSub_smul (Fin.rev i) a]
    exact Cone.layeredDigitSum_smul (w.sys P h7) ha _ (hENondeg (k, i))
  set e : Fin κ × Fin (m + 1) → CoordIndex2 κ m := fun q => (q.1, Fin.rev q.2) with hRevMapEq
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [hRevMapEq, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have hImageUniv : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [hRevMapEq]⟩
  calc (coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = coneSum Finset.univ fun k : Fin κ => coneSum Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine finsetBoxSum_congr fun k _ => ?_
        simp only [nodeShellPoint, infinityShellPoint, Cone.coneSum2, Function.comp]
        exact finsetBoxSum_congr fun i _ => hBinomialEval k i
    _ = coneSum Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.finsetBoxSum_prod (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = coneSum ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        boxSum_comp_injective hK u hu e Finset.univ he
    _ = coneSum Finset.univ u := by rw [hImageUniv]

end ZetaTheory.CarryTransformProbability
