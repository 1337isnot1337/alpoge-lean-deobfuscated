/- Reading edition
Shows that window cutouts agree with bounded profiles below a prime away from weight
one, identifies block Gram products with cross-energies and masses with total weights,
and proves a lower bound for a marked model fiber pairing. Warning:
`layered_digit_sum_decomposition` is a shared name left unchanged. It states that lower
bound, not a decomposition equality. The field name `uniform_zilber_pink_of_reduction`
supplies the standard window conventions here, with no Zilber–Pink statement.
-/

module

public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.F.FibreInterpInftyGramBound
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.ZeroEstimates.C.ConeGramIdentitiesAndShiftContinuity
public import P.ZeroEstimates.P.ProjectivePairProfileConeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ProfileWindowEquivalence

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem cut_out_in_weight_eq_of_ne_one {p : ℕ} (hW : StandardWindowConventions) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : ZeroEstimates.cut2 p γ μ = γ μ := by
  unfold ZeroEstimates.cut2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem mem_Ioo_one_prime_of_cut_ne_zero {p : ℕ} (hW : StandardWindowConventions) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : ZeroEstimates.cut2 p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold ZeroEstimates.cut2 at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem ae_ne_one_volume : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem blockMinGram_eq_crossEnergy2 {p : ℕ} [Fact p.Prime] (hW : StandardWindowConventions) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    ZeroEstimates.Cone.blockMinGram p n a b = crossEnergy n a b := by
  rcases hhi with rfl | hhi
  · simp [ZeroEstimates.Cone.blockMinGram, crossEnergy]
  unfold ZeroEstimates.Cone.blockMinGram crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold AuxiliaryTheory.CoordinateModels.logInner
  rw [integral_log_measure_eq_div_of_support (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one_volume] with μ hμ
    rw [cut_out_in_weight_eq_of_ne_one hW hhi (ha m) μ hμ, cut_out_in_weight_eq_of_ne_one hW hhi (hb m) μ hμ]
  · have h1 : ZeroEstimates.cut2 p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact mem_Ioo_one_prime_of_cut_ne_zero hW h1

theorem mass_eq_totalWeight {p : ℕ} [Fact p.Prime] (hW : StandardWindowConventions) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    ZeroEstimates.Cone.mass2 p n a = totalWeight5 n a := by
  rcases hhi with rfl | hhi
  · simp [ZeroEstimates.Cone.mass2, totalWeight5]
  unfold ZeroEstimates.Cone.mass2 totalWeight5
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold AuxiliaryTheory.CoordinateModels.logIntegral
  rw [integral_log_measure_eq_div_of_support (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one_volume] with μ hμ
    rw [cut_out_in_weight_eq_of_ne_one hW hhi (ha m) μ hμ]
  · exact mem_Ioo_one_prime_of_cut_ne_zero hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem isDecreasingProfile_constProfile (n : ℕ) (r : ℝ≥0) : IsDecreasingProfile n (prefixProfile n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact le_rfl
    · simp
  · unfold prefixProfile; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold prefixProfile; simp [show ¬ m < n by omega]

theorem smul_constProfile_one (n : ℕ) (t : ℝ≥0) : (t • prefixProfile n fun _ => (1 : ℝ≥0)) = prefixProfile n fun _ => t := by
  funext j μ
  simp only [prefixProfile, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem layered_digit_sum_decomposition (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    [DecidableEq σ] (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, IsDecreasingProfile sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (hStepCompatibility : isInterlacedProfile e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (hSigmaLeLo : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (hNotInfty : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ fixedRemainder : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedRemainder ∧
      zc v = σ' • (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ fixedRemainder))
    (hzi : ∃ fixedTerm : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧
      zc OnePoint.infty = hi.toNNReal • (coneSum Finset.univ (Sum.elim
        (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ fixedTerm))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {normBound : ℝ} (hNormZcLe : ∀ v ∈ insert OnePoint.infty N, norm2 (zc v) ≤ normBound)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (hPLowerBound : 8 * √(sc.n : ℝ) * ((N.card + 1) * normBound) ≤ (P : ℕ)) :
    N.card * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - 2 * Fintype.card Pl ≤
      pairing2 (fibreInterp (P : ℕ) (insert OnePoint.infty N) zc s)
        (coneSum Finset.univ (Sum.elim
          (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have hOneLeLo : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) hSigmaLeLo
  have hLoNonneg : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hLoCoe : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg
  have hHiCoe : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hZeroOrHiLtP : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have hSupport : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans hOneLeLo (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have hNondegE : ∀ α, Uniform2 (E α) := fun α =>
    hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have hNondegPairs : ∀ π, Uniform2 (pair2 (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Rest → ZMod ((P : ℕ) ^ sc.n)) :=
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
  have hIndep : Uniform2 fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniform_fibers_equiv (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ fixedRemainder : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedRemainder ∧
      zc v = coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ fixedRemainder := by
    intro v hv
    obtain ⟨fixedRemainder, ⟨I, hI⟩, hFamilyZCastSucc⟩ := hz v hv
    refine ⟨σ' • fixedRemainder, ⟨I, EventMeasure.fixed_smul hI σ'⟩, ?_⟩
    rw [hFamilyZCastSucc, smul_box, AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 2
    funext x
    rcases x with π | i
    · exact (SaturatedFiltration.shearPair_smul (w.sys P hPrimeGeSeven) (hst _) (hst _) σ' (hNondegPairs π) v).symm
    · exact (layeredDigitSum_smul (w.sys P hPrimeGeSeven) (hst _) σ' (hNondegE _)).symm
  have hExists : ∃ fixedTerm : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧
      zc OnePoint.infty = coneSum Finset.univ (Sum.elim
        (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ fixedTerm := by
    obtain ⟨fixedTerm, ⟨I, hI⟩, hFamilyZCastSucc⟩ := hzi
    refine ⟨hi.toNNReal • fixedTerm, ⟨I, EventMeasure.fixed_smul hI _⟩, ?_⟩
    rw [hFamilyZCastSucc, smul_box, AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← layeredDigitSum_smul (w.sys P hPrimeGeSeven) (isDecreasingProfile_constProfile sc.n 1) _ (hNondegE _), smul_constProfile_one]
    · simp only [Sum.elim_inr]
      rw [← layeredDigitSum_smul (w.sys P hPrimeGeSeven) (isDecreasingProfile_constProfile sc.n 1) _ (hNondegE _), smul_constProfile_one]
  have hNormLeP : 8 * √(sc.n : ℝ) * norm2 (fibreInterp (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := EvaluationPoints.norm_fibreInterp_le_sum (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, norm2 (zc v) ≤ (N.card + 1) * normBound := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => norm2 (zc v)) normBound hNormZcLe
      rw [Finset.card_insert_of_notMem hNotInfty, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans hPLowerBound
  have key := FibreInterpInftyLowerBound.le_gram_fibreInterp_insert_infty (w.sys P hPrimeGeSeven) w.uniform_zilber_pink_of_reduction (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(hStepCompatibility π m μ).1, (hStepCompatibility π m μ).2.1⟩) (fun π m μ => (hStepCompatibility π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, hLoCoe]; simpa using hOneLeLo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [hLoCoe, hHiCoe]; exact hhi)
    (fun π m μ h => by rw [hLoCoe, hHiCoe]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [hLoCoe, hHiCoe]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) hIndep N hNotInfty hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, hLoCoe]; exact hSigmaLeLo) (by rw [hHiCoe]; exact hp) zc
    hz' hExists s hs hNormLeP
  have hg : ∀ α, blockMinGram (P : ℕ) sc.n (st α) (st α) = crossEnergy sc.n (st α) (st α) :=
    fun α => blockMinGram_eq_crossEnergy2 w.uniform_zilber_pink_of_reduction hZeroOrHiLtP (hSupport α) (hSupport α)
  have hm : ∀ α, ZeroEstimates.Cone.mass2 (P : ℕ) sc.n (st α) = totalWeight5 sc.n (st α) :=
    fun α => mass_eq_totalWeight w.uniform_zilber_pink_of_reduction hZeroOrHiLtP (hSupport α)
  have hSumUp : ∑ π, pairBlockMinGram (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, blockMinGram (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = totalSelfEnergy sc.n st := by
    unfold totalSelfEnergy pairBlockMinGram
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, PairDecomposition.up, PairDecomposition.lo]
  have hSumLo : ∑ π, ZeroEstimates.Cone.mass2 (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, ZeroEstimates.Cone.mass2 (P : ℕ) sc.n (st (e (Sum.inr i))) = lowerTotalWeight e sc.n st := by
    unfold lowerTotalWeight
    simp only [hm]
  beta_reduce at key
  rw [hSumUp, hSumLo, hHiCoe] at key
  exact key

end ZetaTheory.IsAdmissibleZeta.ProfileWindowEquivalence
