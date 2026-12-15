/- Reading edition
Controls modular wraparound under a single coordinate shear and derives prime power
approximation estimates for the resulting pair of cones.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.S.SinglePlaneExpansionDistribution
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.ZeroEstimates.R.RationalApproximantToleranceEnlargement
public import P.ZeroEstimates.R.RationalBoxSumApproximation
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.SinglePairShearReduction

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.TransferCertificate

private theorem prob_mono12 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem measure_or_le_add (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  unfold prob
  exact measureReal_union_le _ _

private theorem nondegenerate_eval3 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : SampleDomain → ∀ α, ZMod (q α)} (hDataZ : Uniform2 Z) (α : τ) : Uniform2 fun o => Z o α := by
  have hb : isBalancedMap (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    uniform_fibers_surjective_add_hom _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hDataZ.comp hb

private theorem prob_zmod_le_card_div_modulus {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : FiniteEntropy.prob P ≤ (s.card : ℝ) / n := by
  classical
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem approximation_error_le_half_inv {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    hKBound6 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have hSizeNonneg3 : 0 < M := by linarith
  unfold hKBound6
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul hSizeNonneg3.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hInvMFourthMulTBound : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one hSizeNonneg3]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have hHalfInvMSqEq : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [hHalfInvMSqEq]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem single_shear_lo_eq {σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.shearMatrix u X (e.lo ()) = X (e.lo ()) := by
  have hSymmLoEqInl : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [PairDecomposition.shearMatrix, PairDecomposition.shear5, hSymmLoEqInl]

private theorem measure_shear_wrap_le_inv {σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : SampleDomain → Box Q} (hB : Uniform2 B) :
    prob (fun o => ((e.shearMatrix u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have hUpperNondegenerate : Uniform2 fun o => B o (e.up ()) := nondegenerate_eval3 hB _
  have hQUpperPos : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have hAbsUQLowerKLeQUpper : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ hQUpperPos]
    have := mul_le_mul_of_nonneg_right hAbsUQLowerKLeQUpper (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.shearMatrix (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z hDataZ
      rw [not_le] at hDataZ
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hMulValLeMulQ : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.shear_matrix_up]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ prob (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          prob_mono12 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          Locality.prob_uniform_pred hUpperNondegenerate (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          prob_zmod_le_card_div_modulus _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.shearMatrix u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z hDataZ
      rw [not_lt] at hDataZ
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hMulValLeMulQ : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hZValLtQUpper : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.shear_matrix_up]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast hMulValLeMulQ.trans hDataZ
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast hZValLtQUpper
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have hNatAbsUEqM : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ prob (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          prob_mono12 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          Locality.prob_uniform_pred hUpperNondegenerate (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          prob_zmod_le_card_div_modulus _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, hNatAbsUEqM]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem exists_threshold_shear_first_moment_bound (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (e : PairDecomposition Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : SampleDomain → Box Q, Uniform2 B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.PathApproximation ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => B o α) →
          dist (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B))
              (w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))).mean2| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu hUAux he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half; have he0 := sc.tPowInvPos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have hTPos2 : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with hMDef
  have hM1 : sc.T ≤ M := by rw [hMDef]; exact le_self_pow₀ hOneLeT (by omega)
  have hSizeNonneg3 : 0 < M := by linarith
  have hMFourthLeTPow : M ^ 4 ≤ sc.T ^ c := by
    rw [hMDef, ← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowCPos : 0 < sc.T ^ c := by positivity
  have hELeInvMFourth : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) hMFourthLeTPow)
  have hInvMFourthLeInvMHundredth : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have hInvMLeTDivTenThousand : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [hMDef, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have hInvMPos : 0 < M⁻¹ := by positivity
  have hTauLeE : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]; linarith [sc.power_bound, (div_le_one hTPos).mpr (show (1:ℝ) ≤ sc.T from hOneLeT)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tauBound2]
  set upperLift : SampleDomain → ZMod (Q (e.up ())) := fun o => e.shearMatrix u (B o) (e.up ()) with hLiftDef
  set lowerPoint : SampleDomain → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with hPointMap2
  have hSU : Uniform2 fun o => e.shearMatrix u (B o) := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) _ hB
  have hUpperLiftNondegenerate : Uniform2 upperLift := nondegenerate_eval3 hSU (e.up ())
  have hLowerPointNondegenerate : Uniform2 lowerPoint := nondegenerate_eval3 hB (e.lo ())
  have hY : (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B = (J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint := by
    have h : (fun o => e.shearMatrix u (B o) (e.lo ())) = lowerPoint := funext fun o => single_shear_lo_eq e u (B o)
    rw [← h]
    exact Approximation15.stack_eq_up_add_lo e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx upperLift hUpperLiftNondegenerate
  obtain ⟨lowerApprox, hLowerApproxSpec, hdy⟩ := (J (e.lo ())).approx lowerPoint hLowerPointNondegenerate
  set S : ℝ := sc.G * M with hSEq3
  have hOneLeG : 1 ≤ sc.G := by linarith
  have hGLeS : sc.G ≤ S := by rw [hSEq3]; nlinarith
  have hHundredLeS : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have hEMLeOne : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hELeInvMFourth.trans (hInvMFourthLeInvMHundredth.trans (by linarith)) : sc.e ≤ M⁻¹) hSizeNonneg3.le
      rwa [inv_mul_cancel₀ hSizeNonneg3.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, hSEq3]; nlinarith
    have hOneLeGDivE : 1 ≤ sc.G / sc.e := hGLeS.trans (h1.trans le_rfl) |>.trans' hOneLeG
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ hOneLeGDivE (by norm_num)
    linarith [sc.lambdaLe]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, hSEq3]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ hSizeNonneg3.ne'
    nlinarith
  obtain ⟨z, hZSpec, hz, hZApprox⟩ := exists_rat_box_sum_approx w.additionLawsExistIff sc.ω hHundredLeS le_rfl hδ1 hGLeS hGLeS hGLeS hGLeS hΛ hyx hLowerApproxSpec
  have hDistZLeErrorSum : dist z ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint) ≤
          dist z (yx ⊞₂ lowerApprox) + dist (yx ⊞₂ lowerApprox) ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y upperLift) + dist lowerApprox ((J (e.lo ())).Y lowerPoint)) :=
          add_le_add hz (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ hDOne => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, hZSpec.mono ?_ ?_, ?_⟩
    · linarith
    · have hLogGLeG : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hLogTLeG : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos hTPos).trans (by linarith)
      have hLogSLeCAddThreeMulG : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [hSEq3, Real.log_mul (by linarith) hSizeNonneg3.ne', hMDef, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left hLogTLeG (by positivity)
        linarith
      have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have hScaledLogSBound : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ hLogSLeCAddThreeMulG hLogSNonneg (by positivity)
        linarith
      have hDoubleGLeScaledSq : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have hTripleGProductEq : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have hScaledGSqAssoc : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have hScaledGSqNonneg : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with hTauPrimeDef
    have hττ' : sc.τ ≤ τ' := by
      rw [hTauPrimeDef]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have hInvMLeOne : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [hTauPrimeDef]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have hPrimePowLeYPow : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.bounded2 P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [hPrimePowLeYPow P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.bounded2 P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.depthBound2
    obtain ⟨upperLimit, hUpperJPow⟩ := Setup2.RationalApproximantFamily.of_radius_le w (J (e.up ())).toRationalApproximantFamily (J (e.up ())).toBoundedStep (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨orderIdeal3, hLowerJPow⟩ := Setup2.RationalApproximantFamily.of_radius_le w (J (e.lo ())).toRationalApproximantFamily (J (e.lo ())).toBoundedStep (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have hUpperNames := upperLimit.names upperLift hUpperLiftNondegenerate
    have hLowerNames := orderIdeal3.names lowerPoint hLowerPointNondegenerate
    rw [hUpperJPow] at hUpperNames
    rw [hLowerJPow] at hLowerNames
    have hk := approximation_error_le_half_inv hT hM1
    have hJointGoodPrimes := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hUpperNames hLowerNames) hZApprox
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hJointGoodPrimes (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, hCoordinateBound, -⟩ E ⟨hENondeg, hEApprox⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set linearCombination : SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with hMapDef
    have hUpNeLo : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have hMapNondeg : Uniform2 linearCombination := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : isBalancedMap f := uniform_fibers_surjective_add_hom f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne hUpNeLo.symm]⟩)
      exact hENondeg.comp hf
    have hELoNondeg : Uniform2 (E (e.lo ())) := nondegenerate_eval3 hENondeg (e.lo ())
    have hMismatchLeTauPrime : prob (fun o => linearCombination o ≠ project2 _ (lift2 upperLift) o) ≤ τ' := by
      calc prob (fun o => linearCombination o ≠ project2 _ (lift2 upperLift) o) ≤
            prob (fun o => (E (e.up ()) o ≠ project2 _ (lift2 fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ project2 _ (lift2 fun o => B o (e.lo ())) o) ∨
              ((e.shearMatrix u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine prob_mono12 fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [hMapDef, hLiftDef, project2, lift2] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (measure_or_le_add _ _).trans (add_le_add ((measure_or_le_add _ _).trans (add_le_add (hEApprox _) (hEApprox _)))
              (measure_shear_wrap_le_inv e hTPowCPos hu hUAux hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) hMFourthLeTPow
            rw [hTauPrimeDef]; linarith
    have hxE := hx linearCombination ⟨hMapNondeg, hMismatchLeTauPrime⟩
    have hLowerApprox := hy (E (e.lo ())) ⟨hELoNondeg, (hEApprox (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.restrictValue P ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint)) (w.A.restrictValue P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.reduceFiltration_dist_le P _ _).trans ?_
      rw [dist_comm]; exact hDistZLeErrorSum
    have d3 : dist (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P lowerApprox)
        (w.A.restrictValue P ((J (e.up ())).Y upperLift) ⊞₂ w.A.restrictValue P ((J (e.lo ())).Y lowerPoint)) ≤ sc.e + sc.e :=
      (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ((w.reduceFiltration_dist_le P _ _).trans hdx) ((w.reduceFiltration_dist_le P _ _).trans hdy))
    have hReducedSumDist : dist (w.A.restrictValue P ((J (e.up ())).Y upperLift) ⊞₂ w.A.restrictValue P ((J (e.lo ())).Y lowerPoint))
        (w.cone2 P sc.n (st (e.up ())) linearCombination ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * hKBound6 (2 * τ') sc.T) + (sc.e + 4 * hKBound6 (2 * τ') sc.T) :=
      (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hxE hLowerApprox)
    have d := dist_triangle4 (w.A.restrictValue P ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint)) (w.A.restrictValue P z)
      (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P lowerApprox) (w.cone2 P sc.n (st (e.up ())) linearCombination ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ())))
    have hSumTriangle := dist_triangle (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P lowerApprox)
      (w.A.restrictValue P ((J (e.up ())).Y upperLift) ⊞₂ w.A.restrictValue P ((J (e.lo ())).Y lowerPoint))
      (w.cone2 P sc.n (st (e.up ())) linearCombination ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ())))
    have hErrorLeHalfInvM : hKBound6 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [hTauPrimeDef]; exact hk
    have hdist : dist (w.A.restrictValue P ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint))
        (w.cone2 P sc.n (st (e.up ())) linearCombination ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have hUnitSubEqOne : mass2 ((w.A.res P).M.Sub Unit) = 1 := AuxiliaryTheory.PrimeCoordinates.ForwardStep.mass_eq_one (w.A.res P)
    have hm := AuxiliaryTheory.Filtration2.abs_degree_sub_le_dist hUnitSubEqOne (w.A.restrictValue P ((J (e.up ())).Y upperLift ⊞₂ (J (e.lo ())).Y lowerPoint))
      (w.cone2 P sc.n (st (e.up ())) linearCombination ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(degree_reduce P _).1, AuxiliaryTheory.Filtration2.degree_box, (J (e.up ())).mean upperLift hUpperLiftNondegenerate, (J (e.lo ())).mean lowerPoint hLowerPointNondegenerate, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end ZetaTheory.IsAdmissibleZeta.SinglePairShearReduction
