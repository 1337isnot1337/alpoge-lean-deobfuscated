/- Reading edition
Proves that residues of algebraic integers reduce compatibly between prime power levels,
that mismatch measures add, and that approximation predicates persist under reduction,
padding, profile change or raising precision.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.D.DecreasingProfilesAndModularReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem measureReal_mono_of_imp {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem reduce_gatherAt_succ (w : Setup2 L) (P : Nat.Primes) (m : ℕ) (x : 𝓞 L) :
    AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) m (w.primePowerReduction P (m + 1) x) = w.primePowerReduction P m x := by
  unfold Setup2.primePowerReduction
  split_ifs with hP
  · exact w.atBadPrimes P hP m x
  · simp [AuxiliaryTheory.PrimeCoordinates.reduce2]

private theorem reduce_gatherAt_of_le (w : Setup2 L) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) (x : 𝓞 L) :
    AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (w.primePowerReduction P n x) = w.primePowerReduction P j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  induction k with
  | zero =>
    show AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (w.primePowerReduction P j x) = _
    rw [reduce_eq_castHom (P := P) (Nat.le_refl j)]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j))) (RingHom.id _)) _
  | succ k ih =>
    have e1 : AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (w.primePowerReduction P (j + k + 1) x) =
        AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) (j + k) (w.primePowerReduction P (j + k + 1) x)) := by
      rw [reduce_eq_castHom (P := P) (by omega : j ≤ j + k + 1), reduce_eq_castHom (P := P) (by omega : j ≤ j + k),
        reduce_eq_castHom (P := P) (by omega : j + k ≤ j + k + 1)]
      exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j)))
        ((ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j ≤ j + k)) (ZMod ((P : ℕ) ^ j))).comp
          (ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j + k ≤ j + k + 1)) (ZMod ((P : ℕ) ^ (j + k)))))) _
    show AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (w.primePowerReduction P (j + k + 1) x) = _
    rw [e1, reduce_gatherAt_succ, ih]

private theorem disagreement_le_add {w : Setup2 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ} {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)}
    {V : SampleDomain → 𝓞 L} (h : prob (fun o => E o ≠ w.primePowerReduction P n (V o)) ≤ τ) (h' : prob (fun o => E' o ≠ w.primePowerReduction P n (V o)) ≤ τ') :
    prob (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.primePowerReduction P n (V o)} ∪ {o | E' o ≠ w.primePowerReduction P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc prob (fun o => E o ≠ E' o) = pairConsistencyIndicator.real {o | E o ≠ E' o} := rfl
    _ ≤ pairConsistencyIndicator.real ({o | E o ≠ w.primePowerReduction P n (V o)} ∪ {o | E' o ≠ w.primePowerReduction P n (V o)}) := measureReal_mono hsub
    _ ≤ pairConsistencyIndicator.real {o | E o ≠ w.primePowerReduction P n (V o)} + pairConsistencyIndicator.real {o | E' o ≠ w.primePowerReduction P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h h'

theorem Setup2.Bounds5.reduce2 {w : Setup2 L} {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L} (h : w.Bounds5 P n t E V) :
    w.Bounds5 P j t (fun α o => AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (E α o)) V := by
  refine ⟨nondegenerate_reduce_of_le hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine measureReal_mono_of_imp fun o hA hB => hA ?_
  show AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (E α o) = w.primePowerReduction P j (V α o)
  rw [hB]; exact reduce_gatherAt_of_le w P hjn _

theorem Setup2.HasWeightedApprox.extend_by_zero2 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → 𝓞 L} {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → SampleDomain → 𝓞 L) :
    w.HasWeightedApprox ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hsa : ∀ x, IsDecreasingProfile n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact isDecreasingProfile_zero n
  have h0 : w.toBase5.coneSum2 P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β))
      (fun β => E (Sum.inr β)) = 0 :=
    w.toBase5.conePoint_zero_profile P h7 (nondegenerate_comp_injective Sum.inr_injective hE.1)
  rw [w.toBase5.cone_sum_sum_type_split P h7 hsa hE.1, h0, box_zero]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨nondegenerate_comp_injective Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem Setup2.HasWeightedApprox.weights_perturb {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasUniformProfileBounds ω S n a) (hb : HasUniformProfileBounds ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.logDistanceSq2 (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → SampleDomain → 𝓞 L} {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a V B e) : w.HasWeightedApprox ω S n b V B (e + r) := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (hErrorNonneg19 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.weightSum3, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hd := w.toBase5.dist_sq_cone_sum_eq_block_sum P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.toBase5.coneSum2 P n (a P) E) (w.toBase5.coneSum2 P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.toBase5.coneSum2 P n (a P) E) (y := w.toBase5.coneSum2 P n (b P) E)]
    calc dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (b P) E)
        ≤ dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) E) +
          dist (w.toBase5.coneSum2 P n (a P) E) (w.toBase5.coneSum2 P n (b P) E) := dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem Setup2.HasWeightedApprox.raise_order_of_vanishing {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S j a) {V : σ → SampleDomain → 𝓞 L} {B e : ℝ}
    (h : w.HasWeightedApprox ω S j a V B e) : w.HasWeightedApprox ω S n a V B e := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, fun P hP E hE => ?_⟩
  rw [w.toBase5.cone_eq_cone_reduce P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.reduce2 hjn)

theorem Setup2.HasWeightedApprox.model_integral_pos {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n a V) (hst : HasUniformProfileBounds ω S j a)
    {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) : w.HasWeightedApprox ω S j a V B (e + 1 / S) := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hInvSLeOne : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvSNonneg : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have hInvSLeInvHundred : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (hErrorNonneg19 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.weightSum3, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, hPBound, H, hH⟩ := htP P hP
    have hHReal := hH.reduce2 (j := j) hjn
    have hStP := hst.1 P hP
    have h1 : dist (w.reduce2 P y) (w.toBase5.coneSum2 P j (a P) (fun α o => AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w.toBase5.cone_eq_cone_reduce P hjn hStP.1 hH.1]
      exact hf P hP H hH
    have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
    have hτ1 : tau2 S ≤ S⁻¹ := by unfold tau2; exact pow_le_of_le_one hInvSNonneg hInvSLeOne (by norm_num)
    have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hJLogPLeS : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hLogNonneg) hPBound
    have hNeLeTau : ∀ α, prob (fun o => AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (H α o) ≠ E α o) ≤ tau2 S + tau2 S := fun α =>
      disagreement_le_add (hHReal.2 α) (hE.2 α)
    have h2 := w.toBase5.dist_conePoint_le_of_prob_ne P hStP.1 hStP.2 hHReal.1 hE.1 (by linarith) (by linarith) hNeLeTau
    have hSqrtNonneg : 0 ≤ hKBound6 (tau2 S + tau2 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := scaled_entropy_error_le_inv_pow hS (by linarith) (by linarith : tau2 S + tau2 S ≤ 5 * tau2 S)
      (mul_nonneg (Nat.cast_nonneg _) hLogNonneg) hJLogPLeS
    have h4 : 4 * S * (Fintype.card σ : ℝ) * hKBound6 (tau2 S + tau2 S) (j * Real.log P) ≤
        4 * S * S * hKBound6 (tau2 S + tau2 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) hSqrtNonneg
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one hInvSNonneg hInvSLeOne (by norm_num)
    calc dist (w.reduce2 P y) (w.toBase5.coneSum2 P j (a P) E)
        ≤ dist (w.reduce2 P y) (w.toBase5.coneSum2 P j (a P) (fun α o => AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (H α o))) +
          dist (w.toBase5.coneSum2 P j (a P) (fun α o => AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j (H α o))) (w.toBase5.coneSum2 P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end ZeroEstimates.Field.Quantitative2
