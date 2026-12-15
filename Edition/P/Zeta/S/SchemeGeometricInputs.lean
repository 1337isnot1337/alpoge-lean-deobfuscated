/- Reading edition
Defines scaled and lifted branch maps on projective points and proves nondegeneracy,
profile scaling, Gram domination, and good-prime injectivity bounds needed to assemble
geometric scheme inputs.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.I.InterlacedDigitProfileInterpolation
public import P.Zeta.L.LayeredDigitSumGramComparison
public import P.Zeta.U.UnimodularTransformGramBounds
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.W.WeightedPrimeReductionInjectivity
public import P.ZeroEstimates.L.LayeredDigitSumFiberInterpTransfer
public import P.PrimeCoordinates.P.PrimeShiftInvariantBranchPoints
public import P.PrimeCoordinates.M.MassNormalizedLevelSpanInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SchemeGeometricInputs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZeroEstimates.Cone ZetaTheory.IsAdmissibleZeta

def hError (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : PairDecomposition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  pairedCone (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def resBranchMap (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : PairDecomposition Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (x : OnePoint (algClosureZMod P)) :
    (w.A.res P).M.F :=
  (w.core P).shiftIncrement (hError w P h7 n e st σ' E (Function.invFun (embed2 (P : ℕ)) x))

theorem univ_eq_up_lo_and_ne {σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem branch_eval_int_eq_add {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (h : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (v : ℤ) :
    pairedCone S n a c E₁ E₂ (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p v) =
      layeredDigitSum S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ := by
  rw [layeredDigitSum_shear_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem interp_branch_le_gram_bound {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} (hW : StandardWindowConventions) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, IsDecreasingProfile n (st α)) (hSpec33 : isInterlacedProfile e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (hNuP : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (hSigmaLeLo : (σ' : ℝ) ≤ lo) (hHiLe4 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (((k : ℝ≥0) * σ')⁻¹ • fibreInterp p (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices p ν) (fun v => pairedCone S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p s)) (partitionValue W V) ≤
      pairing2 (coneSum2 S n (fun _ => b) E) (partitionValue W V) := by
  classical
  obtain ⟨huniv, hUnivAux⟩ := univ_eq_up_lo_and_ne e
  set a := st (e.up ()) with hAEq6
  set c := st (e.lo ()) with hcEq8
  set E₁ : SampleDomain → ZMod (p ^ n) := fun ω => E ω (e.up ()) with hFirstNondeg2
  set E₂ : SampleDomain → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with hESecond
  set N := AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices p ν with hN
  have hPairNondegenerate : Uniform2 (pair2 E₁ E₂) := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_fin_two_iff_pair (E := fun α ω => E ω α) hE hUnivAux
  have hCardNEqK : N.card = k := AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.card_prime_projective_line hNuP
  have hThreeLeCardN : 3 ≤ N.card := hCardNEqK ▸ hk
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hSigmaCastPos : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : IsDecreasingProfile n a := hst _
  have hc : IsDecreasingProfile n c := hst _
  have hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(hSpec33 () i μ).1, (hSpec33 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := hSpec33 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have hACastLeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [hCardNEqK]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ hKPos]
        nlinarith
      · nlinarith
  have hPairIndepConst : Indep (pair2 E₁ E₂) (fun _ : SampleDomain => ()) := FiniteProbability.indep_const_unit hPairNondegenerate.1
  have hy : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => ImportedChain.fixedByStabilizer_zero _
  have hs := ZetaTheory.WeightedStepFiberCompatibility.fibre_interp_interlaced_profiles S hW ha hc hac σ' hThreeLeCardN hd hPairNondegenerate hPairIndepConst hy (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p s)
  simp only [MetricCone.box_zero, ImportedGap.forty_sigma_le_two_hundred_sq] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [hCardNEqK]]
  have hKNeZero : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hSigmaNeZero : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have hScaled8 : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hKNeZero, one_mul]
  rw [hScaled8]
  set sh := transferAmount N.card (σ' • a) (σ' • c) with hShiftLift2
  have hScaledInterlacing : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨scaledA, hC'', hScaledBounds⟩ := constant_mix_shifted_admissible (N := N) hW (Independence5.isDecreasingProfile_smul3 ha σ') (Independence5.isDecreasingProfile_smul3 hc σ')
    hScaledInterlacing hThreeLeCardN hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => ZeroEstimates.cut2 p ((σ' • a) m - sh m) with cutOutFamily
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => ZeroEstimates.cut2 p ((σ' • c) m + sh m) with cutOutCoeff
  have hShiftedPairEq : pairedCone S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p s) =
      pairedCone S n A'' C'' E₁ E₂ (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p s) :=
    SaturatedFiltration.shiftedStep_congr_window S (fun i μ hμ => by simp [cutOutFamily, ZeroEstimates.cut2, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [cutOutCoeff, ZeroEstimates.cut2, Set.indicator_of_mem hμ]) _
  have hX : Uniform2 (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (DigitCombination.nondegenerate_shear2 hPairNondegenerate (s : ZMod (p ^ n))).toPaired
  rw [hShiftedPairEq, branch_eval_int_eq_add S scaledA hC'' (fun m μ hμ => (hScaledBounds m μ hμ).2) hPairNondegenerate s, MetricCone.smul_box,
    ← layeredDigitSum_smul S scaledA _ hX, ← layeredDigitSum_smul S hC'' _ hPairNondegenerate.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with hZeroEq
  have hMulVecUpEq : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair hUnivAux, hUnivAux, hUnivAux.symm,
      Matrix.one_apply]
  have hTransformedFamilyEq : coneSum2 S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      layeredDigitSum S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n (σ'⁻¹ • C'') E₂ := by
    rw [coneSum2, huniv, DigitPartitions.finsetBoxSum_pair hUnivAux]
    congr 1
    · simp only [hZeroEq, ite_true]
      congr 1
      funext ω
      exact (hMulVecUpEq ω).1
    · simp only [hZeroEq, hUnivAux.symm, ite_false]
      congr 1
      funext ω
      exact (hMulVecUpEq ω).2
  have hModifiedFamilySpec : ∀ α, IsDecreasingProfile n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [hZeroEq, h, ite_true]; exact Independence5.isDecreasingProfile_smul3 scaledA _
    · simp only [hZeroEq, h, ite_false]; exact Independence5.isDecreasingProfile_smul3 hC'' _
  have hCutLeSelf : ∀ (f : ℝ → ℝ≥0) μ, ZeroEstimates.cut2 p f μ ≤ f μ := fun f μ => by
    unfold ZeroEstimates.cut2
    exact Set.indicator_le_self _ _ μ
  have hSigmaPos : 0 < σ' := pos_iff_ne_zero.2 hSigmaNeZero
  have hModifiedBLeB : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have hInvSigmaMulALe : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ hSigmaPos]
      refine (hCutLeSelf _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [hZeroEq, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact hInvSigmaMulALe.trans (hle _ m μ)
    · simp only [hZeroEq, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
      · exact le_trans (mul_le_mul_of_nonneg_left (hScaledBounds m μ hμ).1 (by positivity)) hInvSigmaMulALe
      · simp [cutOutCoeff, ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hDetIsUnit : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ hUnivAux]
    simp
  rw [← hTransformedFamilyEq]
  exact ZetaTheory.SelectedCoordinatePairs.gram_cone_unimodular_le S hModifiedFamilySpec hb hModifiedBLeB g hDetIsUnit hE hV

theorem nondegenerate_pair_of_ne4 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) :
    Uniform2 (pair2 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem isDecreasingProfile_smul7 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem nondegenerate_fst_of_pair2 {p n : ℕ} [Fact p.Prime] {A B : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 A B)) : Uniform2 A :=
  h.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem nondegenerate_snd_of_pair2 {p n : ℕ} [Fact p.Prime] {A B : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 A B)) : Uniform2 B :=
  h.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem up_ne_lo2 {σ : Type} (e : PairDecomposition Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem branch_at_int_eq_layered_add {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (h : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (v : ℤ) :
    pairedCone S n a c E₁ E₂ (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace p v) =
      layeredDigitSum S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ := by
  rw [layeredDigitSum_shear_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem evaluation_eq_projective_specialization (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : PairDecomposition Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, IsDecreasingProfile n (st α))
    (hSpec33 : isInterlacedProfile e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    (∀ v, resBranchMap w P h7 n e st σ' E (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      σ' • (w.cone2 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.cone2 P n (st (e.lo ())) (E (e.lo ())))) ∧
    supportFiberLimit (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) (resBranchMap w P h7 n e st σ' E)
        (((s : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      (w.core P).shiftIncrement (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν) (hError w P h7 n e st σ' E) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s)) := by
  have hUpLoNondegenerate : Uniform2 (pair2 (E (e.up ())) (E (e.lo ()))) := nondegenerate_pair_of_ne4 hE (up_ne_lo2 e)
  have hsa : IsDecreasingProfile n (σ' • st (e.up ())) := isDecreasingProfile_smul7 (hst _) σ'
  have hScaled8 : IsDecreasingProfile n (σ' • st (e.lo ())) := isDecreasingProfile_smul7 (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hSpec33 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = embed2 (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P (ν v)) :=
      (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.prime_embedding_integer_node (ν v)).symm
    simp only [resBranchMap]
    rw [hr, Function.leftInverse_invFun (embed2 (P : ℕ)).injective]
    simp only [hError]
    rw [branch_at_int_eq_layered_add (w.sys P h7) hsa hScaled8 hint hUpLoNondegenerate (ν v)]
    have hu1 : Uniform2 (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      nondegenerate_fst_of_pair2 (AuxiliaryTheory.PrimeCoordinates.DigitCombination.nondegenerate_shear2 hUpLoNondegenerate _)
    have hu2 : Uniform2 (E (e.lo ())) := nondegenerate_snd_of_pair2 hUpLoNondegenerate
    rw [layeredDigitSum_smul (w.sys P h7) (hst _) σ' hu1, layeredDigitSum_smul (w.sys P h7) (hst _) σ' hu2, ← MetricCone.smul_box,
      Core.pushforward_smul, Core.pushforward_add]
    simp only [Setup2.cone2, h7, dite_true]
  · simp only [AuxiliaryTheory.PrimeCoordinates.fibreInterp, Core.shiftIncrement]
    rw [← supportFiberLimit_map]
    congr 1
    rw [AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem forMostGoodPrimes_inj_and_ne (c : ℕ) (hc : 1 ≤ c) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (hR : ScaleConditions2 c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (hKBound15 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (hLogHBound : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (hNuAbsLe2 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : TransferCertificate.admissiblePoint ν (s, 1)) (hSLe5 : (|s| : ℝ) ≤ H) :
    sc.ω.ForMostGoodPrimes (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, hRLeftCondition, hRRightCondition, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hRLeftCondition
  have hHundredLeBetaT : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) hRRightCondition)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.bounded2 P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have hTOneHundredthLeT : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hKLeT : (k : ℝ) ≤ sc.T := hKBound15.trans hTOneHundredthLeT
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, hWitness⟩
    exact hs.2 v (by rw [hWitness]; ring)
  have hAbsLeH : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v hWitness
    rw [hN, Finset.mem_image] at hWitness
    obtain ⟨u, _, rfl⟩ := hWitness
    exact_mod_cast hNuAbsLe2 u
  have hM := most_primes_injOn_reduction sc.ω hH hAbsLeH hsN (by exact_mod_cast hSLe5)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hTSqLeGDivE : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have hELeOneDivT : sc.e ≤ 1 / sc.T := sc.power_bound
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.threshold_le_half
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.lambdaLe
  have hLambdaPos : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogTwoHLeTAddOne : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ hLambdaPos]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 hLogTwoHLeTAddOne hLogTwoHNonneg (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v hVCondition => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) hVCondition
    exact hs.2 v (by rw [this]; ring)


end ZetaTheory.SchemeGeometricInputs
