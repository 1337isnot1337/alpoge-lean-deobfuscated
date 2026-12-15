/- Reading edition
Bounds the Gram pairing of an interpolated residue field fibre with an approximating
element, accounting for profile contributions and explicit perturbation errors.
-/

module
public import P.Zeta.P.ProfileIntegralInterpolationBound
public import P.Zeta.T.TransferPrimeFibreGramLowerBound
public import P.ZeroEstimates.P.ProjectivePairProfileConeProperties
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.InterpolationGramBounds

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.IsAdmissibleZeta ZetaTheory.WeightedStepFiberCompatibility ZeroEstimates.EvaluationPoints

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]

open Classical in
theorem interpolation_gram_lower_bound (w : ZeroEstimates.Setup2) (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, IsDecreasingProfile n (st α)) (hSizeBound29 : isInterlacedProfile e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (hPGe : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hSigmaLeLo : (σ' : ℝ) ≤ lo)
    (points5 : Fin k → (w.A.res P).M.F) {t δ₁ normSqBound : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ coeffs5 : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer coeffs5 ∧
      dist (points5 v) ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5)) ≤ t)
    (hnx : ∀ v, norm2 (points5 v) ≤ normSqBound) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (approx3 : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (approx3 v) (σ' • points5 v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (normSqBound + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P ν v) = approx3 v) →
      k * σ' * totalSelfEnergy n st - levelMassDrop e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * norm2 yr + t * (k * (σ' * (normSqBound + t)))) ≤
        pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P ν)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) yr := by
  intro z hz
  choose coeffs5 hResidual2 hd using hxr
  set zc2 : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => coneSum Finset.univ (Sum.elim
    (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (zc2 x ⊞₂ coeffs5 h.choose) else 0
  have hZcAtNu : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have hChooseEqV : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, hChooseEqV]
  have hENondeg : ∀ α, Uniform2 (E α) := fun α =>
    hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hUpNeLo : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have hPairENondeg : ∀ π, Uniform2 (pair2 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(hUpNeLo π).symm]
  have hZcAtNuEqSum : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • coeffs5 v := by
    intro v
    rw [hZcAtNu v, MetricCone.smul_box, hBt, AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 2
    funext j
    rcases j with π | i
    · exact (ZeroEstimates.Cone.SaturatedFiltration.shearPair_smul (w.sys P hPGe) (hst _) (hst _) σ' (hPairENondeg π) _).symm
    · exact (layeredDigitSum_smul (w.sys P hPGe) (hst _) σ' (hENondeg _)).symm
  have hIP : ∀ v, FixedByFiniteCoordStabilizer (σ' • coeffs5 v) := by
    intro v
    obtain ⟨I, hI⟩ := hResidual2 v
    exact ⟨I, EquivariantPartitions.fixed_smul hI σ'⟩
  have hZcAtNuNormBound : ∀ v, norm2 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (normSqBound + t) := by
    intro v
    rw [hZcAtNu v, MetricCone.normOf_smul]
    have h1 := ImportedChain.norm_le_norm_add_dist ((w.core P).shiftIncrement
      (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v)) (points5 v)
    rw [((w.core P).gram_norm_pushforward (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v)
      (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v)).2, dist_comm] at h1
    have h2 : norm2 (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v) ≤ normSqBound + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, norm2 (zc x) ≤ k * (σ' * (normSqBound + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, norm2 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (normSqBound + t) := Finset.sum_le_sum fun v _ => hZcAtNuNormBound v
      _ = k * (σ' * (normSqBound + t)) := by simp
  have hScaledNormLeP : 8 * √(n : ℝ) * norm2 (fibreInterp (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((norm_fibreInterp_le_sum C zc _).trans hsum) (by positivity)
  have key := prime_fibre_gram_lower_of_profiles w e st n hst hSizeBound29 hle hsupp hlo hlh hhi hs1 P hPGe hLp E hE ν hinj σ' hSigmaLeLo zc
    (fun v => ⟨σ' • coeffs5 v, hIP v, hZcAtNuEqSum v⟩) s hp hScaledNormLeP
  set δ : ℝ := max (δ₁ + σ' * t) 0 with hDeltaEq8
  have hDeltaNonneg : 0 ≤ δ := le_max_right _ _
  have hDistLeDelta : ∀ v, dist (z (intLiftPoints P ν v)) ((w.core P).shiftIncrement (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, hZcAtNu v, Core.pushforward_smul]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (approx3 v) (σ' • (w.core P).shiftIncrement (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v))
        ≤ dist (approx3 v) (σ' • points5 v) + dist (σ' • points5 v)
            (σ' • (w.core P).shiftIncrement (zc2 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ coeffs5 v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [MetricCone.dist_smul_smul]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have hApproxEstimate := transfer_fibre_gram_lower_to_closure w P ν s zc _ key z hDeltaNonneg hDistLeDelta yr hyr
  have hDeltaNormProductLe : (k : ℝ) * δ * norm2 yr ≤ k * (δ₁ + σ' * t) * norm2 yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [hDeltaEq8, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, norm2 (zc x) ≤ t * (k * (σ' * (normSqBound + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end ZetaTheory.InterpolationGramBounds
