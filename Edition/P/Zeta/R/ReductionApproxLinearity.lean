/- Reading edition
Shows the reduction map is approximately additive and approximately homogeneous, with
distance errors of order e, extending to finite sums by combining local closeness at most
good primes.
-/

module
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.Zeta.R.ResidueConeSumAdditivity
public import P.Zeta.B.BoxSumPrimeApproximation
public import P.Zeta.C.ConeScalarHomogeneity
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.C.ConcatenatedWitnessFoldEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ReductionApproxLinearity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_le_of_local_close (hω : w.Support2 sc.ω) (hCLogTNonneg : w.supportedSet ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.PathApproximation x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.PathApproximation x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (hOneLeE4 : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.hundred_le_T
  have hTBound := sc.threshold_le_half
  have he0 := sc.tPowInvPos
  have hG : 100 ≤ sc.G := hT.trans hTBound
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have hGLe15 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have hClassBound := ConeScaling.lower_tail_factor_le_two_div_pow (d := (Fintype.card w.D : ℝ)) (cl := w.supportedSet) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) hGLe15 hB' sc.lambdaLe
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.supportedSet * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_le_of_reductions_close hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have hEDivTLe : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have hOneLeTSq : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem decreasing_of_shiftChain {m : ℕ} {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a) : ∀ τ, IsDecreasingProfile m (a τ) := by
  obtain ⟨-, -, g, -, -, hForallTau⟩ := ha
  exact fun τ => (hForallTau τ).1

theorem window_conventions_of_quarter {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)}
    {V : Unit → SampleDomain → 𝓞 L} (h : w.conjugatesNearResidues P n (sc.τ / 4) E V) : w.conjugatesNearResidues P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.tauPos])⟩

open Classical in
theorem reduce_add_dist_le {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (ha' : ShiftChainCondition w sc c B m a') (haEq2 : ShiftChainCondition w sc c B m (a + a')) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : dist (R.evalOrZero (a + a') q X) (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q X) ≤ 15 * sc.e := by
  obtain ⟨hCLogTNonneg, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨-, -, M0⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R haEq2 hq hX
  obtain ⟨hy0, -, hFirstBound14⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  obtain ⟨hMember, -, M2⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha' hq hX
  rw [hn] at M0 hFirstBound14 M2
  obtain ⟨hA, hC⟩ := BoxSumApproximation2.approx_box_add_and_prime_dist_le sc hIn hCLogTNonneg hy0 hMember (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω M0 hFirstBound14) M2) hC
  have hMostPrimes5 : sc.ω.ForMostGoodPrimes (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.reduce2 P (R.evalOrZero (a + a') q X)) (w.reduce2 P (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q X)) ≤ 5 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc haEq2 hq hX P hP
    have hRenamed := window_conventions_of_quarter (sc := sc) hE
    have e0 : dist (w.reduce2 P (R.evalOrZero (a + a') q X))
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E hRenamed
    have e1 : dist (w.reduce2 P (R.evalOrZero a q X))
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ≤ sc.e := d1 E hRenamed
    have e2 : dist (w.reduce2 P (R.evalOrZero a' q X))
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a' p.2) (E p)) ≤ sc.e := d2 E hRenamed
    have hCA := ResidueConeAdditivity.cone_sum_add_profiles (w := w) P (decreasing_of_shiftChain ha) (decreasing_of_shiftChain ha') E (by convert hE.1)
    replace e0 : dist (w.reduce2 P (R.evalOrZero (a + a') q X))
        ((coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ⊞₂
          (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.reduce2 P (R.evalOrZero (a + a') q X))) hCA.symm).trans_le e0
    have hDistDecomp := dist_box_eq_of_compatible (w.reduce2 P (R.evalOrZero a q X)) (w.reduce2 P (R.evalOrZero a' q X))
      (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p))
      (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a' p.2) (E p))
    have t1 := dist_triangle (w.reduce2 P (R.evalOrZero (a + a') q X))
      ((coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ⊞₂
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a' p.2) (E p)))
      (w.reduce2 P (R.evalOrZero a q X) ⊞₂ w.reduce2 P (R.evalOrZero a' q X))
    have t2 := dist_triangle (w.reduce2 P (R.evalOrZero (a + a') q X)) (w.reduce2 P (R.evalOrZero a q X) ⊞₂ w.reduce2 P (R.evalOrZero a' q X))
      (w.reduce2 P (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q X))
    rw [dist_comm] at hDistDecomp d3
    linarith
  have := dist_le_of_local_close hIn hCLogTNonneg (R.approx X haEq2 hq hX) hA le_rfl le_rfl le_rfl (by linarith) hMostPrimes5
  linarith

open Classical in
theorem reduce_smul_dist_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (hShiftScaled : ShiftChainCondition w sc c B m (κ • a)) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : dist (R.evalOrZero (κ • a) q X) (κ • R.evalOrZero a q X) ≤ 12 * sc.e := by
  obtain ⟨hCLogTNonneg, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨-, -, M0⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R hShiftScaled hq hX
  obtain ⟨-, -, hFirstBound14⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  rw [hn] at M0 hFirstBound14
  have hT := sc.hundred_le_T
  have he0 := sc.tPowInvPos
  have hG : 100 ≤ sc.G := hT.trans sc.threshold_le_half
  have hA := ZeroEstimates.Field.Quantitative2.Setup2.pathApproximation_smul w (R.approx X ha hq hX) hκ (by linarith)
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω M0 hFirstBound14
  have hMostPrimes5 : sc.ω.ForMostGoodPrimes (1 / 10 + 1 / 10) fun P =>
      dist (w.reduce2 P (R.evalOrZero (κ • a) q X)) (w.reduce2 P (κ • R.evalOrZero a q X)) ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
    have hRenamed := window_conventions_of_quarter (sc := sc) hE
    have e0 : dist (w.reduce2 P (R.evalOrZero (κ • a) q X))
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E hRenamed
    have e1 : dist (w.reduce2 P (R.evalOrZero a q X))
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ≤ sc.e := d1 E hRenamed
    have hCS := ConeScaling.boxSum_cone_smul w P (decreasing_of_shiftChain ha) κ E (by convert hE.1)
    replace e0 : dist (w.reduce2 P (R.evalOrZero (κ • a) q X))
        (κ • coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.reduce2 P (R.evalOrZero (κ • a) q X))) hCS.symm).trans_le e0
    rw [ZeroEstimates.Field.Quantitative2.Setup2.reduction_smul3]
    have hDistSmulLe : dist (κ • w.reduce2 P (R.evalOrZero a q X))
        (κ • coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (AuxiliaryTheory.MetricCone.dist_smul_smul κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le hDistSmulLe)).trans (by linarith))
  have hEDivTSqLe : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have hGLe15 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.power_bound.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := dist_le_of_local_close hIn hCLogTNonneg (R.approx X hShiftScaled hq hX) hA (by linarith) hGLe15 hEDivTSqLe (by norm_num) hMostPrimes5
  linarith

theorem reduce_list_sum_dist_le {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → GaloisWeightFamily L} (hc : 1 ≤ c)
    (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (hSumChain : ∀ s : Finset ν, ShiftChainCondition w sc c B m (∑ i ∈ s, a i))
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (l : List ν) (hl : l.Nodup) :
    dist (R.evalOrZero (l.map a).sum q X) ((l.map fun i => R.evalOrZero (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : ShiftChainCondition w sc c B m (l.map a).sum := by
      have h := hSumChain l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : ShiftChainCondition w sc c B m (a i + (l.map a).sum) := by
      have h := hSumChain (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := reduce_add_dist_le R hc (ha i) hS hiS hq hX
    have h2 := dist_box_eq_of_compatible (R.evalOrZero (a i) q X) (R.evalOrZero (l.map a).sum q X) (R.evalOrZero (a i) q X)
      ((l.map fun i => R.evalOrZero (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.evalOrZero (a i + (l.map a).sum) q X) (R.evalOrZero (a i) q X ⊞₂ R.evalOrZero (l.map a).sum q X)
      (R.evalOrZero (a i) q X ⊞₂ (l.map fun i => R.evalOrZero (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem dist_gather_add_box_le {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a')
    (haEq2 : ShiftChainCondition w sc c B m (a + a')) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (a + a') q X) (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := reduce_add_dist_le R hc ha ha' haEq2 hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hOneLeTSq : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_smul_profile_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hShiftScaled : ShiftChainCondition w sc c B m (κ • a)) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (κ • a) q X) (κ • R.evalOrZero a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := reduce_smul_dist_le R hκ hc ha hShiftScaled hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hOneLeTSq : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_gather_sum_box_sum_le {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → GaloisWeightFamily L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (hs : ShiftChainCondition w sc c B m (∑ i, a i))
    (hSumChain : ∀ s : Finset ν, ShiftChainCondition w sc c B m (∑ i ∈ s, a i))
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (R.evalOrZero (∑ i, a i) q X) (coneSum Finset.univ fun i => R.evalOrZero (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := reduce_list_sum_dist_le R hc ha hSumChain hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (coneSum Finset.univ fun i => R.evalOrZero (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.evalOrZero (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end ZetaTheory.RealizationSystem.ReductionApproxLinearity
