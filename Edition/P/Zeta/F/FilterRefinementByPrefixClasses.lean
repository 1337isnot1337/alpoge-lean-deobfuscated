/- Reading edition
Defines fiber classes and prefix classes of transformed rows, proves their locality and
entropy bounds, and iterates reweighting to show the filter family meets the required
quality inputs for suitable constants.
-/

module

public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.R.RefiningPartitionSubcone
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.FilterRefinement

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def fiberClass (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem fiberClass_eq_iff (f : Γ → β) (a b : Γ) : fiberClass f a = fiberClass f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ fiberClass f a := by simp [fiberClass]
    rw [h] at ha
    simpa [fiberClass] using ha
  · intro h
    ext y
    simp [fiberClass, h]

end Classes

variable {w : ZeroEstimates.Setup2}

theorem partition_fiberClass {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : SampleDomain → Γ) :
    partitionValue w.A.toEquivariantModel (fun o => fiberClass f (X o)) = partitionValue w.A.toEquivariantModel (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => fiberClass f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => fiberClass_eq_iff f (X a) (X b)
  unfold partitionValue
  rw [hk]

theorem norm_finsetBoxSum_le {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le _ _).trans (add_le_add le_rfl ih)

theorem norm_partition_le {Θ : Type} {Z : SampleDomain → Θ} (hDataZ : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    norm2 (partitionValue w.A.toEquivariantModel Z) ≤ σ := by
  have h2 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hDataZ
  have h0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section AuxLemmas3

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def prefixClass (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  fiberClass fun x => prefixRows v i (T x)

theorem prefix_eq_of_le (v : IntegralProjectivePoint) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : prefixRows v j x = prefixRows v j y) : prefixRows v i x = prefixRows v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem loc_prefixClass (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : SampleDomain → Γ} (hX : Loc X) :
    Loc fun o => prefixClass v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show prefixClass v T i (X x) = prefixClass v T i (X y)
  rw [hI hxy]

theorem entropy_prefixClass_le (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    H (fun o => prefixClass v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => prefixClass v T i (X o)) ≤ H X :=
    entropy_le_of_measurable hX.1 fun ω ω' h => by simp only [h]
  rw [Uniform2.H hX] at h1
  exact h1.trans hH

def iteratedReweight (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → StructuralData w Γ
  | 0 => TransferCertificate.topPath
  | k + 1 => reweight 1 (prefixClass v T k) (iteratedReweight v T k)

theorem iterate_family_prop (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) (k : ℕ) :
    (iteratedReweight (w := w) v T k).Y X =
      coneSum (Finset.range k) fun i => partitionValue w.A.toEquivariantModel fun o => prefixClass v T i (X o) := by
  obtain ⟨𝒦, hFamilyCond, hmem⟩ := ZetaTheory.GradedFlag.StepPathGramFormula.exists_flat_subcone_of_refining (w := w) X hX (prefixClass v T) (by
    intro i j hij a b hab
    simp only [prefixClass, fiberClass_eq_iff] at hab ⊢
    exact prefix_eq_of_le v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, DigitPartitionGeometry.finsetBoxSum_empty]
  | succ k ih =>
    rw [DigitPartitionGeometry.box_sum_range_succ hFamilyCond (fun i _ => hmem i), ← ih]
    show (iteratedReweight (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => prefixClass v T k (X o)) = _
    rw [one_smul]

theorem filterFamily_Y_eq (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) :
    (filterFamily (w := w) m v T).Y X =
      coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixClass v T i (X o) := by
  show filterSum (w := w) v T X = _
  unfold filterSum
  congr 1
  funext i
  exact (partition_fiberClass (w := w) (fun x => prefixRows v i (T x)) X).symm

theorem iterate_quality {S S₁ δ σ : ℝ} (hr : ApproxRegime S S₁ δ) (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (hNonneg6 : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (hKBLe : k * b ≤ S / 10 ^ 9) :
    HasUniformPathApproximation (iteratedReweight (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.topPath w.additionLawsExistIff, by simp [iteratedReweight, TransferCertificate.topPath]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have hKBLe2 : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at hKBLe ⊢; nlinarith) hKBLe
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.hBase3
      simp only [NNReal.coe_one]
      linarith
    have step := pathApprox_reweight hr 1 h1 (prefixClass v T k) hσ hSigmaLeSOne (entropy_prefixClass_le v T k hH) hk' hKBLe2 (ih hk' hKBLe2)
    refine pathApprox_mono step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem exists_const_filter_inputs : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ZeroEstimates.Setup2) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    ApproxRegime S S₁ δ → ∀ (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    HasUniformPathApproximation (filterFamily (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      familyNorm (filterFamily (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ hSigmaLeSOne hH hR hD
  have hS₁ := hr.hBase3
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.lo_le2
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div hDeltaPos).mpr (le_trans hr.hInvLeOne hσ))
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  have hNonneg6 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have hScaledLogBound : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have hLogFactorNonneg : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := iterate_quality (w := w) hr v T hσ hSigmaLeSOne hH rfl rfl ha0 hNonneg6 m (hScaledLogBound.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [filterFamily_Y_eq, ← iterate_family_prop (w := w) v T X hX m]
    refine pathApprox_mono hacc hScaledLogBound hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : SampleDomain → Γ, Uniform2 X
    · obtain ⟨X, hX⟩ := hex
      rw [unselectedFactor_eq_normFromZero _ X hX, filterFamily_Y_eq]
      calc norm2 (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixClass v T i (X o))
          ≤ ∑ i ∈ Finset.range m, norm2 (partitionValue w.A.toEquivariantModel fun o => prefixClass v T i (X o)) :=
            norm_finsetBoxSum_le _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            norm_partition_le (loc_prefixClass v T i hX.1) (by linarith) (entropy_prefixClass_le v T i hH X hX)
        _ = m * σ := by simp
    · unfold familyNorm
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end AuxLemmas3

end ZetaTheory.Base.FilterRefinement
