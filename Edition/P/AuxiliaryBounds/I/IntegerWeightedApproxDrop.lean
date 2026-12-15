/- Reading edition
Integer-valued version of dropping independent components from weighted approximation
properties and extracting a rational point approximating local reductions at every
weighted prime.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.N.NeZeroForSumElim
import P.AuxiliaryBounds.C.ConeProjectionAndNondegeneracy
import P.AuxiliaryBounds.R.RationalPointApproximationQuality
import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
import P.AuxiliaryBounds.R.RationalPointsNearProjections
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.Auxiliary.C.CatZeroProjectionProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem Setup2.HasWeightedApprox.drop {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ}
    {V' : σ' → SampleDomain → ℤ} (ht : ShiftChainCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V')) (ha : ShiftChainCondition ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (E' : σ' → SampleDomain → ZMod ((P : ℕ) ^ n)),
      Bounds5 (tau2 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (pair2 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.HasWeightedApprox ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.HasWeightedApprox ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, hOneLeG14, hSLarge4, hDeltaSmall4, hSBound, hScaleBound43, hGapBound5, hIndBound2⟩ := growthScale_consequences2 hreg
  have hS : 100 ≤ S := hreg.1
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hfy⟩ := h
  have hLoc6 : Loc (fun o α => V α o) := Loc.stack ha.1
  have hLeCeil5 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have hNPos7 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowLeOne5 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, hApprox40⟩ := w.exists_rat_near_projection_core ω (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hSLarge4 hDeltaSmall4
    (by linarith) (R := S ^ 3) (B := B) hSBound (by linarith) hLoc6 hy hNPos7 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) hIndBound2
  choose! E E' hHom3 using hind
  have hu' : IsRat w.d u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := log_growth_poly_le hS hOneLeG14 hreg.2.2.1 hN2; linarith)
  have hTauLower : 0 ≤ tau2 S := by unfold tau2; positivity
  have hCubeAddErrorLeSeventh : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.rational_approx_of_local_closeness hreg ha hu' hCubeAddErrorLeSeventh E (fun P hP => ?_) hErrorNonneg19 (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := hHom3 P hP
    exact ⟨(nondeg_sum_elim_split hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hApprox40 hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    obtain ⟨hH, hi⟩ := hHom3 P hP
    obtain ⟨hst, hEntryBound18, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, IsDecreasingProfile n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have hFixed : Bounds5 (tau2 S) (E P) V := ⟨(nondeg_sum_elim_split hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have hGammaLe10 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hEntryBound18 α i μ)
    have hτ1 : tau2 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : tau2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    set valueMatrix : SampleDomain → σ → ℤ := fun o α => V α o with hMemV4
    set xa := Cone.coneSum2 (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.coneSum2 (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : stabilizerProj valueMatrix xj = stabilizerProj valueMatrix xa := proj_cone_sum_elim_eq (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (stabilizerProj valueMatrix xa) ≤ 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P) :=
      dist_cone_proj_le (w.sys P h7) hst hGammaLe10 ha.1 hTauLower hτ1 hFixed
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [w.cone_eq_core_cone h7] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have hSqrtNonneg11 : 0 ≤ hKBound6 (2 * tau2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hnNonneg : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P)
          ≤ 4 * S * S * hKBound6 (2 * tau2 S) (n * Real.log P) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) hnNonneg hnl
    have hE := small_errors_le_inv_sq hS hLeCeil5 hk
    rw [w.cone_eq_core_cone h7]
    calc dist (w.A.restrictValue P u) ((w.core P).shiftIncrement xa)
        ≤ dist (w.A.restrictValue P u) ((w.core P).shiftIncrement (stabilizerProj valueMatrix xa)) +
            dist ((w.core P).shiftIncrement (stabilizerProj valueMatrix xa)) ((w.core P).shiftIncrement xa) := dist_triangle _ _ _
      _ = dist (w.A.restrictValue P u) ((w.core P).shiftIncrement (stabilizerProj valueMatrix xj)) + dist xa (stabilizerProj valueMatrix xa) := by
          rw [h2, (w.core P).isometry_shift_increment.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem Setup2.HasWeightedApprox.exists_uniform_reduction_error_bound {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} (ha : ShiftChainCondition ω S n a V) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.HasWeightedApprox ω S n a V B e) :
    ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (stabilizerProj (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V →
        dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, hOneLeG14, hSLarge4, hDeltaSmall4, hSBound, hScaleBound43, hGapBound5, hIndBound2⟩ := growthScale_consequences2 hreg
  have hS : 100 ≤ S := hreg.1
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hfy⟩ := h
  have hLoc6 : Loc (fun o α => V α o) := Loc.stack ha.1
  have hLeCeil5 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have hNPos7 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowLeOne5 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, hApprox40⟩ := w.exists_rat_near_projection_core ω (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hSLarge4 hDeltaSmall4
    (by linarith) (R := S ^ 3) (B := B) hSBound (by linarith) hLoc6 hy hNPos7 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) hIndBound2
  set valueMatrix : SampleDomain → σ → ℤ := fun o α => V α o with hMemV4
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.A.restrictValue P u) ((w.core P).shiftIncrement (stabilizerProj valueMatrix x)) ≤
      dist (w.A.restrictValue P y) ((w.core P).shiftIncrement x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with hQDef
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith) (by have := log_growth_poly_le hS hOneLeG14 hreg.2.2.1 hN2; linarith)
  · have hK := stabilizer_fixed_closed_subcone (X := w.A.M.F) valueMatrix
    calc dist u (stabilizerProj valueMatrix u) ≤ dist u (stabilizerProj valueMatrix y) :=
          CompleteCATZeroSpace.dist_proj_le (hK.1.closed_convex_nonempty hK.2) u (subcone_projection_estimates hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (small_errors_le_inv hS hLeCeil5)
  · intro P
    have := hErrorNonneg19 P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := weighted_sum_exceptional_le ω (f := f) (c := S⁻¹ ^ 2) hC hApprox40
    have hErrorLeInvS : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have hInvSPos : 0 < S⁻¹ := inv_pos.2 hS0
      have hInvSLe : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hInvSLe hInvSPos.le
      have hInvSSixthLeSq : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      have hInvSSeventhLeSq : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      have hInvSNinthLeSq : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    obtain ⟨hst, hEntryBound18, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have hGammaLe10 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hEntryBound18 α i μ)
      have hTauLower : 0 ≤ tau2 S := by unfold tau2; positivity
      have hτ1 : tau2 S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : tau2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.coneSum2 (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (stabilizerProj valueMatrix xa) ≤ 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P) :=
        dist_cone_proj_le (w.sys P h7) hst hGammaLe10 ha.1 hTauLower hτ1 hE
      have h1 := hq xa
      rw [w.cone_eq_core_cone h7] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have hSqrtNonneg11 : 0 ≤ hKBound6 (2 * tau2 S) (n * Real.log P) := Real.sqrt_nonneg _
        have hnNonneg : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log P)
            ≤ 4 * S * S * hKBound6 (2 * tau2 S) (n * Real.log P) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) hnNonneg hnl
      have hAux := small_errors_le_inv_sq hS hLeCeil5 hk
      rw [w.cone_eq_core_cone h7]
      calc dist (w.A.restrictValue P u) ((w.core P).shiftIncrement xa)
          ≤ dist (w.A.restrictValue P u) ((w.core P).shiftIncrement (stabilizerProj valueMatrix xa)) +
              dist ((w.core P).shiftIncrement (stabilizerProj valueMatrix xa)) ((w.core P).shiftIncrement xa) := dist_triangle _ _ _
        _ = dist (w.A.restrictValue P u) ((w.core P).shiftIncrement (stabilizerProj valueMatrix xa)) + dist xa (stabilizerProj valueMatrix xa) := by
            rw [(w.core P).isometry_shift_increment.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : norm2 (w.A.restrictValue P u) ≤ S ^ 3 + 1 := by
        rw [(degree_reduce P u).2]
        exact le_trans (hu.range.norm_le_of_boundedBy (mass_sub_eq_one w.A)).1 (by linarith)
      have hm := w.model_norm_le_sq ha hP hE.1
      have hd : dist (w.A.restrictValue P u) (w.coneSum2 P n (a P) E) ≤ norm2 (w.A.restrictValue P u) + norm2 (w.coneSum2 P n (a P) E) := by
        unfold norm2
        exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm 0])
      have := hErrorNonneg19 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem Setup2.Has2.drop {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : SizeParams ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.Has2 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.Has2 ω S n a q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have hCardLeS : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have hLeftProp : HasUniformProfileBounds ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, hCardLeS, hnl⟩
  have hQProp : SizeParams ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := exists_nondegenerate_indep ((α : σ') → ZMod (q' α)) hX.1
  set mergedFun : (β : σ ⊕ σ') → SampleDomain → ZMod (Sum.elim q q' β) := fun β =>
    Sum.rec (motive := fun β => SampleDomain → ZMod (Sum.elim q q' β)) (fun α => X α) (fun α o => Y o α) β with hXFamilyNondeg
  have hU : Uniform2 fun o β => mergedFun β o := by
    have := Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm
    convert this using 1
    funext o β
    cases β <;> rfl
  have hApply := h mergedFun hU
  set V : σ → SampleDomain → ℤ := fun α => lift2 (X α) with hV
  set V' : σ' → SampleDomain → ℤ := fun α => lift2 fun o => Y o α with hV'
  have hLiftEq : (fun β => lift2 (mergedFun β)) = Sum.elim V V' := by
    funext β
    cases β <;> rfl
  rw [hLiftEq] at hApply
  have htJ : ShiftChainCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := shift_chain_of_integer_lifts (by linarith) ⟨hst, hcard, hnl⟩ hq hU
    rwa [hLiftEq] at this
  have htA : ShiftChainCondition ω S n a V := shift_chain_of_integer_lifts (by linarith) hLeftProp hQProp hX
  refine Setup2.HasWeightedApprox.drop hreg htJ htA ?_ hB he hApply
  intro P hP
  have hSizeAll : ∀ β, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' β := fun β => by
    push_cast; exact (hq β).2 P hP
  have hm : ∀ β, (P : ℕ) ^ n ≤ Sum.elim q q' β := fun β => by
    have h1 := hSizeAll β
    have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' β by nlinarith)
  obtain ⟨E, Q, hESpec, hQSpec2, hRelSpec2⟩ := exists_independent_residue_decoder hX hY.1 hYX.symm (m := (P : ℕ) ^ n) fun α => hm (Sum.inl α)
  have hENondeg : Uniform2 fun o α => E α o := nondeg_of_pair_nondeg hESpec
  have hYIndepXE : Indep (fun o α => Y o α) (pair2 (fun o α => X α o) (fun o α => E α o)) :=
    hQSpec2.symm.mono (fun ω ω' h => h) fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨E', Q', hESpec2, hQSpec, hRelSpec⟩ := exists_independent_residue_decoder (X := fun α o => Y o α) hY (hX.1.pair2 hENondeg.1) hYIndepXE
    (m := (P : ℕ) ^ n) fun α => hm (Sum.inr α)
  have hEPrimeNondeg : Uniform2 fun o α => E' α o := nondeg_of_pair_nondeg hESpec2
  have hEDet : determinedBy (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have hEIndepEPrime : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (hQSpec.mono hEDet fun ω ω' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨nondeg_sum_elim_of_indep hENondeg hEPrimeNondeg hEIndepEPrime, ?_⟩, ?_⟩
  · rintro (α | α)
    · exact le_trans (lift_mismatch_le_of_mod (Q := fun o => (Q α o : ℕ)) (hRelSpec2 α)) (div_le_tau_of_mul_pow_le hS (hSizeAll (Sum.inl α)))
    · exact le_trans (lift_mismatch_le_of_mod (Q := fun o => (Q' α o : ℕ)) (hRelSpec α)) (div_le_tau_of_mul_pow_le hS (hSizeAll (Sum.inr α)))
  · refine hQSpec.mono hEDet fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    simp only [hV, lift2, congrFun h.1 α]

end ZeroEstimates
