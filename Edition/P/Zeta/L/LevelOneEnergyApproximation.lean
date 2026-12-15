/- Reading edition
Extends the level one interpolation energy bound from window combinations to bounded
admissible profiles by approximating them, controlling perturbations of the norm, and
passing to the limit as δ tends to zero.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.F.FibreInterpolationNormBound
public import P.Zeta.S.SpecializedCoefficientTruncation
public import P.Zeta.S.ShellPointLipschitzEstimates
public import P.Zeta.C.ConeBoundIntegrandStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells ZetaTheory.ConeBoundStability

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

private theorem rowTable_level_one_eq (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 X) (ZeroEstimates.Cone.prefixProfile 1 Y) i = ZeroEstimates.Cone.prefixProfile 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile]
  split_ifs <;> simp

private theorem rowTable_level_one_decreasing {X Y : ℝ → ℝ≥0} (hX : isBoundedMeasurable X) (hY : isBoundedMeasurable Y) :
    IsDecreasingTable 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 X) (ZeroEstimates.Cone.prefixProfile 1 Y)) := by
  intro i
  rw [rowTable_level_one_eq]
  obtain ⟨hXm, boundX, hBX⟩ := hX
  obtain ⟨hYMeas, boundY, hBoundY⟩ := hY
  refine ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp ((hXm.const_smul _).add hYMeas) ⟨(r - (i : ℕ)) • boundX + boundY, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (hBoundY μ)

private theorem subspaceDistSq_nonneg2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ ZeroEstimates.Cone.logDistanceSq p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sum_specialized_window_table {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : ProfileFamily r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = ZeroEstimates.Cone.prefixProfile 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, windowProfileFamily2 (normalizedProfileAt a (μ k)) (U k) i =
      ZeroEstimates.Cone.prefixProfile 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • indicatorWeight (U k)) := by
  funext m x
  simp only [Finset.sum_apply, windowProfileFamily2, normalizedProfileAt, ha, ZeroEstimates.Cone.prefixProfile]
  split_ifs <;> simp [Finset.sum_apply]

private theorem sum_window_coeff_linear {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • indicatorWeight (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • indicatorWeight (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • indicatorWeight (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem exists_common_window_approximation (hW : ZeroEstimates.StandardWindowConventions) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, isBoundedMeasurable (ω v)) (hc : ∀ v, isBoundedMeasurable (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p ∧ ∃ lam : ℝ≥0, withinBounds p (indicatorWeight (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, ZeroEstimates.Cone.logDistanceSq p 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)) i)
        (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k))) (ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))) i) ≤ δ) ∧
      (∀ v, ZeroEstimates.Cone.logDistanceSq p 1 (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k))) ≤ δ) ∧
      (∀ v, ZeroEstimates.Cone.logDistanceSq p 1 (ZeroEstimates.Cone.prefixProfile 1 (c v)) (ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → ProfileFamily r := fun j =>
    if j.1 = 0 then hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω j.2)) (ZeroEstimates.Cone.prefixProfile 1 (c j.2))
    else if j.1 = 1 then fun _ => ZeroEstimates.Cone.prefixProfile 1 (ω j.2) else fun _ => ZeroEstimates.Cone.prefixProfile 1 (c j.2)
  have hAZero : ∀ v, A (0, v) = hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => ZeroEstimates.Cone.prefixProfile 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => ZeroEstimates.Cone.prefixProfile 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, isBoundedMeasurable X → ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 X) := fun hX =>
    ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp hX.1 hX.2 le_rfl
  have hA : ∀ j, IsDecreasingTable 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [hAZero]; exact rowTable_level_one_decreasing (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := exists_eventually_reindex_sequence (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, windowProfileFamily2 (normalizedProfileAt (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v))) (μ k)) (U k) i =
        hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • indicatorWeight (U k)))
          (ZeroEstimates.Cone.prefixProfile 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • indicatorWeight (U k))) i := fun i => by
      rw [sum_specialized_window_table U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => rowTable_level_one_eq _ _ i),
        rowTable_level_one_eq, sum_window_coeff_linear]
    rw [hAZero] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, windowProfileFamily2 (normalizedProfileAt (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (μ k)) (U k) i =
        ZeroEstimates.Cone.prefixProfile 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • indicatorWeight (U k)) := fun i =>
      sum_specialized_window_table U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := subspaceDistSq_nonneg2 (p := p) 1 (ZeroEstimates.Cone.prefixProfile 1 (ω v))
      (ZeroEstimates.Cone.prefixProfile 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • indicatorWeight (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, windowProfileFamily2 (normalizedProfileAt (fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (c v)) (μ k)) (U k) i =
        ZeroEstimates.Cone.prefixProfile 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • indicatorWeight (U k)) := fun i =>
      sum_specialized_window_table U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := subspaceDistSq_nonneg2 (p := p) 1 (ZeroEstimates.Cone.prefixProfile 1 (c v))
      (ZeroEstimates.Cone.prefixProfile 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • indicatorWeight (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem window_combination_bounded (hW : ZeroEstimates.StandardWindowConventions) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p) (a : κ → ℝ≥0) : isBoundedMeasurable (∑ k, a k • indicatorWeight (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • indicatorWeight (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, indicatorWeight]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem bound_nonneg8 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem cutOut_sub (f g : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (f - g) = ZeroEstimates.cut2 p f - ZeroEstimates.cut2 p g := by
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem nodeShellPoint_congr_cutOut {n : ℕ} {a b : ProfileFamily r} (h : ∀ i m, ZeroEstimates.cut2 p (a i m) = ZeroEstimates.cut2 p (b i m))
    (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v : IntegralProjectivePoint) : nodeShellPoint S n a Z v = nodeShellPoint S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, ZeroEstimates.cut2 p (c m) = ZeroEstimates.cut2 p (d m)) → ∀ E : SampleDomain → ZMod (p ^ n),
      ZeroEstimates.layeredDigitSum S n c E = ZeroEstimates.layeredDigitSum S n d E := by
    intro c d hcd E
    have e : ∀ m, ZeroEstimates.cut2 p (c m - c (m + 1)) = ZeroEstimates.cut2 p (d m - d (m + 1)) := fun m => by
      rw [cutOut_sub, cutOut_sub, hcd, hcd]
    simp only [ZeroEstimates.layeredDigitSum, e]
  have hm : ∀ (c d : ProfileFamily r), (∀ i m, ZeroEstimates.cut2 p (c i m) = ZeroEstimates.cut2 p (d i m)) →
      ∀ E : SampleDomain → Fin (r + 1) → ZMod (p ^ n), ZeroEstimates.Cone.coneSum2 S n c E = ZeroEstimates.Cone.coneSum2 S n d E := by
    intro c d hcd E
    simp only [ZeroEstimates.Cone.coneSum2]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem cutOut_rowTable_eq (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    ZeroEstimates.cut2 p (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 X) (ZeroEstimates.Cone.prefixProfile 1 Y) i m) =
      ZeroEstimates.cut2 p (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p X)) (ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p Y)) i m) := by
  funext μ
  simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile, ZeroEstimates.cut2, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem cutOut_bounded_of_admissible (hW : ZeroEstimates.StandardWindowConventions) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) :
    isBoundedMeasurable (ZeroEstimates.cut2 p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem energyBound_cutOut_eq (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 =
      bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p (ω v)))
        (fun v => ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [ZeroEstimates.Cone.scaledNormalizedWeight, ZeroEstimates.Cone.prefixProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]

private theorem norm_fibreInterp_perturb_le (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → ProfileFamily r}
    (ha : ∀ v, IsDecreasingTable 1 (a v)) (ha' : ∀ v, IsDecreasingTable 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, ZeroEstimates.Cone.logDistanceSq p 1 (a v i) (a' v i) ≤ δ) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (a v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ≤
      norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (a' v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have hMapNondeg : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate
  have hd : dist (fibreInterp p N (fun v => nodeShellPoint S 1 (a v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s)
      (fibreInterp p N (fun v => nodeShellPoint S 1 (a' v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (Admissibility.dist_projective_op_le_sum2 N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (nodeShellPoint S 1 (a v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) (nodeShellPoint S 1 (a' v) (levelOneValues ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := RenamingEquivariance.dist_sq_shellPoint_eq S hMapNondeg (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, norm2 x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (fibreInterp p N (fun v => nodeShellPoint S 1 (a v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s)
    (fibreInterp p N (fun v => nodeShellPoint S 1 (a' v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem le_of_forall_pos_le_add_mul2 {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem norm_fibre_interp_sq_le_bound_add (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, isBoundedMeasurable (ω v)) (hc : ∀ v, isBoundedMeasurable (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    {Δ : Type} {Z' : SampleDomain → Δ} (hZ' : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).isLocalOffBlock Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)))
            (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        norm2 (fibreInterp p N y s) ^ 2 := by
  set F := norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)))
        (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 with hG
  set Y := norm2 (fibreInterp p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have hGNonneg : 0 ≤ G := bound_nonneg8 N _ _ 0
  have hYNonneg : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := exists_common_window_approximation (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, isBoundedMeasurable (∑ k, a v k • indicatorWeight (U k)) := fun v =>
      window_combination_bounded hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, isBoundedMeasurable (∑ k, b v k • indicatorWeight (U k)) := fun v =>
      window_combination_bounded hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := norm_fibreInterp_perturb_le S N ι ℓ y s
      (a := fun v => hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)))
      (a' := fun v => hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k)))
        (ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))))
      (fun v => rowTable_level_one_decreasing (hω v) (hc v)) (fun v => rowTable_level_one_decreasing (hA' v) (hB' v)) hT
    have h2 := fibre_interp_norm_sq_le_bound S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := bound_le_of_close_profiles (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (add_sq_le_weighted _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have hOneAddEpsNonneg : 0 ≤ 1 + ε := by linarith
    have hScaledBound := mul_le_mul_of_nonneg_left h2 hOneAddEpsNonneg
    have h7 := mul_le_mul_of_nonneg_left h3 hOneAddEpsNonneg
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have hOneAddInvEpsNonneg : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact le_of_forall_pos_le_add_mul2 (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hOneAddInvEpsNonneg) hK0)
      (mul_nonneg hOneAddInvEpsNonneg (sq_nonneg _))) (key ε hε)
  have hThreeGAddYNonneg : 0 ≤ 3 * G + Y := by linarith
  refine le_of_forall_pos_le_add_mul2 hThreeGAddYNonneg fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hMinLeEps : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have hMinMulLe := mul_le_mul_of_nonneg_right hMinLeEps hThreeGAddYNonneg
  have hMinMulGLe := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le hGNonneg)
  linarith

theorem norm_sq_fibreInterp_admissible_le (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, isAdmissibleWeight p (ω v)) (hc : ∀ v, isAdmissibleWeight p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    {Δ : Type} {Z' : SampleDomain → Δ} (hZ' : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).isLocalOffBlock Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)))
            (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        norm2 (fibreInterp p N y s) ^ 2 := by
  have hL : (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (c v)))
        (levelOneValues ι r) (ℓ v) ⊞₂ y v) = (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p (ω v)))
        (ZeroEstimates.Cone.prefixProfile 1 (ZeroEstimates.cut2 p (c v)))) (levelOneValues ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [nodeShellPoint_congr_cutOut S (cutOut_rowTable_eq (ω v) (c v))]
  rw [hL, energyBound_cutOut_eq hW N ω c]
  exact norm_fibre_interp_sq_le_bound_add S hW N _ _ (fun v => cutOut_bounded_of_admissible hW (hω v)) (fun v => cutOut_bounded_of_admissible hW (hc v)) ι ℓ hℓ hZ' hy s

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
