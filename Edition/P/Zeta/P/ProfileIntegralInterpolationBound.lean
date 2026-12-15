/- Reading edition
Rewrites weighted profile differences as differences of ordinary integrals to derive an
interpolation Gram bound for paired profiles over a prime field.
-/

module

public import P.Zeta.F.FiniteFieldInterpolationGramBound
public import P.Zeta.S.ShearedBoxFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.InterpolationGramBounds

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.IsAdmissibleZeta ZetaTheory.WeightedStepFiberCompatibility



section Aux

private theorem integrable_on_ioi_of_bounded_support {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

private theorem window_difference_eq_sub (hW : StandardWindowConventions) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (hcMeas : ∀ m, Measurable (c m))
    (hOneLeA3 : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    windowMomentDiff p n a c = totalProfileMass n a - totalProfileMass n c := by
  unfold windowMomentDiff totalProfileMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [ZeroEstimates.integral_logMeasure_eq (fun μ hμ => ?_)]
  · rw [← integral_sub (integrable_on_ioi_of_bounded_support (ham m) (hOneLeA3 m) (ha m))
      (integrable_on_ioi_of_bounded_support (hcMeas m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases hBounds2 : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem hBounds2]
      field_simp
    · rw [Set.indicator_of_notMem hBounds2, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact hBounds2 ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact hBounds2 ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

end Aux

section Core

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]

open Classical in
theorem prime_fibre_gram_lower_of_profiles (w : ZeroEstimates.Setup2) (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, IsDecreasingProfile n (st α)) (hSizeBound29 : isInterlacedProfile e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (hPGe : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hSigmaLeLo : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ coeffs5 : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer coeffs5 ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5)
    (s : ℤ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * totalSelfEnergy n st - levelMassDrop e n st - 2 * Fintype.card Pl ≤
      pairing2 (fibreInterp (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
               (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (coneSum Finset.univ (Sum.elim
          (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  classical
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have hLoNonneg : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hLoCoe : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg
  have hHiCoe : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (Rest → ZMod ((P : ℕ) ^ n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, PairDecomposition.up, PairDecomposition.lo]
  have hIndep : Uniform2 fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniform_fibers_equiv (Equiv.ofBijective f hfb))
  have key := fibreInterp_boxSum_gram_lower (w.sys P hPGe) w.uniform_zilber_pink_of_reduction (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(hSizeBound29 π m μ).1, (hSizeBound29 π m μ).2.1⟩) (fun π m μ => (hSizeBound29 π m μ).2.2.1)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, hLoCoe]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [hLoCoe, hHiCoe]; exact hhi)
    (fun π m μ h => by rw [hLoCoe, hHiCoe]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) hIndep N (σ := σ')
    (by rw [← NNReal.coe_le_coe, hLoCoe]; exact hSigmaLeLo) (by rw [hcard, hHiCoe]; exact_mod_cast hp) zc
    (fun v hvMem => by
      rw [hN, Finset.mem_image] at hvMem
      obtain ⟨u, -, rfl⟩ := hvMem
      exact hz u) _ hNormSmall2
  have hg : ∀ α, blockMinGram (P : ℕ) n (st α) (st α) = crossEnergy n (st α) (st α) :=
    fun α => block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction hLp (hs1 α) (hs1 α)
  have hSumEq : ∑ π, pairBlockMinGram (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, blockMinGram (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = totalSelfEnergy n st := by
    unfold totalSelfEnergy pairBlockMinGram
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, PairDecomposition.up, PairDecomposition.lo]
  have hSumUpLo : ∑ π, windowMomentDiff (P : ℕ) n (st (e.up π)) (st (e.lo π)) = levelMassDrop e n st := by
    unfold levelMassDrop
    refine Finset.sum_congr rfl fun π _ => ?_
    exact window_difference_eq_sub w.uniform_zilber_pink_of_reduction hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  rw [hcard, hSumEq, hSumUpLo] at key
  exact key

end Core

end ZetaTheory.InterpolationGramBounds
