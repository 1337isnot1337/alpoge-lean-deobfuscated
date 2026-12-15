/- Reading edition
Proves shear matrices are units and preserve nondegeneracy, identifies shift increments of
node frames, and supplies explicit power bounds for T ≥ 10^5000 used in error estimates.
-/

module

public import P.Zeta.N.NodeRowTransform
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Pair

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem shearMatrix_isUnit2 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (pascalShiftMatrix r s) := by
  have hU : (pascalShiftMatrix r s).IsUpperTriangular := by
    intro i l hli
    simp only [pascalShiftMatrix]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [pascalShiftMatrix]

theorem nondegenerate_binomialMatrix_map {m : ℕ} [NeZero m] (s : ZMod m) {Z : SampleDomain → Fin (r + 1) → ZMod m} (hDataZ : Uniform2 Z) :
    Uniform2 fun o => binomialMatrix s (Z o) := by
  have hs : Function.Surjective (pascalShiftMatrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (shearMatrix_isUnit2 r s)
  exact hDataZ.comp (uniform_fibers_surjective_add_hom (Matrix.mulVecLin (pascalShiftMatrix r s)).toAddMonoidHom hs)


theorem nondegenerate_component7 {m : ℕ} [NeZero m] {E : SampleDomain → Φ × Fin (r + 1) → ZMod m} (hE : Uniform2 E) (φ : Φ) :
    Uniform2 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (uniform_fibers_surjective_add_hom f hf)

theorem nondegenerate_row_rev {m : ℕ} [NeZero m] {E : SampleDomain → Φ × Fin (r + 1) → ZMod m} (hE : Uniform2 E) (φ : Φ) :
    Uniform2 fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (nondegenerate_component7 hE φ).comp (uniform_fibers_surjective_add_hom f hf)

theorem shiftIncrement_some_eq (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : ProfileFamily r)
    (Z : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).shiftIncrement (nodeShellPoint (w.sys P h) n b Z (some u)) =
      w.coneSum2 P n b (fun i o => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [nodeShellPoint, finiteShellPoint, Cone.coneSum2, Setup2.coneSum2, Setup2.cone2, h, ↓reduceDIte]
  exact ZeroEstimates.shift_finsetBoxSum (w.core P) _ _

theorem shiftIncrement_none_eq (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : ProfileFamily r)
    (Z : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).shiftIncrement (nodeShellPoint (w.sys P h) n b Z none) = w.coneSum2 P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [nodeShellPoint, infinityShellPoint, Cone.coneSum2, Setup2.coneSum2, Setup2.cone2, h, ↓reduceDIte]
  exact ZeroEstimates.shift_finsetBoxSum (w.core P) _ _

theorem dist_node_frames_le (P : Nat.Primes) (n : ℕ) (v : IntegralProjectivePoint) (a : Φ → ProfileFamily r)
    (ha : ∀ φ i, IsDecreasingProfile n (a φ i)) {ϱ : ℝ} (hGammaLe10 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 E) (hRenamed : Uniform2 E') {t : ℝ} (hScalarCondition : 0 ≤ t)
    (hMulTLeOne : (r + 1) * t ≤ 1) (ht : ∀ α, prob (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).shiftIncrement (framedNodeSum (w := w) P n a E v)) ((w.core P).shiftIncrement (framedNodeSum (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * hKBound6 ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ hKBound6 s h := fun _ _ => Real.sqrt_nonneg _
  have hRhoProductNonneg : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * hKBound6 ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (hGammaLe10 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * hKBound6 ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * hKBound6 ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [framedNodeSum, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => hRhoProductNonneg φ
  simp only [framedNodeSum, h, ↓reduceDIte, ZeroEstimates.shift_finsetBoxSum (w.core P)]
  refine (dist_finset_box_sum_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), prob (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have hForAllMapsAndIndices : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      prob (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (FiniteProbability.prob_mono (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((measure_finset_exists_le_sum _ _).trans ?_)
    · by_contra hNonzero
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact hNonzero ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), prob (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have hSuccRMulTNonneg : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [shiftIncrement_none_eq P h, shiftIncrement_none_eq P h]
    have := w.dist_conePoint_le_of_prob_ne P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => hGammaLe10 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (nondegenerate_component7 hE φ) (nondegenerate_component7 hRenamed φ) hSuccRMulTNonneg hMulTLeOne
      (fun i => hForAllMapsAndIndices (fun z => z) i)
    simpa using this
  | some u =>
    rw [shiftIncrement_some_eq P h, shiftIncrement_some_eq P h]
    have := w.dist_conePoint_le_of_prob_ne P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => hGammaLe10 φ i m μ)
      (E := fun i o => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (nondegenerate_binomialMatrix_map _ (nondegenerate_component7 hE φ)) (nondegenerate_binomialMatrix_map _ (nondegenerate_component7 hRenamed φ)) hSuccRMulTNonneg hMulTLeOne
      (fun i => hForAllMapsAndIndices (fun z => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem const_le_rpow_of_large {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le hOneLeT hx
  linarith

theorem mul_rpow_le_rpow_of_exponent_gap {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := const_le_rpow_of_large hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add hTPos4]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTPos4.le _)

theorem error_sum_le_three_inv_pow_four {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hTPos4.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ hTPos4, ← Real.rpow_add_one hTPos4.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le hTPos4.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTPos4.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add hTPos4]; norm_num
    rw [e2] at hs
    have hTRpowSubOneSplit : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub hTPos4, Real.rpow_add hTPos4, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [hTRpowSubOneSplit]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add hTPos4, ← ha]; exact hW
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have b2 := mul_rpow_le_rpow_of_exponent_gap (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg hTPos4.le (-(4 : ℝ))
  linarith

theorem tau_le_T_neg_eighty_four {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ hTPos4, ← Real.rpow_add_one hTPos4.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le hTPos4.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTPos4.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem prefactor_le_rpow_neg84 {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hTauPos : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := tau_le_T_neg_eighty_four hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub hTPos4, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add hTPos4]
    field_simp
    ring
  have b := mul_rpow_le_rpow_of_exponent_gap (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 hTauPos.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem isDecreasingProfile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem rpow_neg_half_sum_le {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have hExponentEq3 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [hExponentEq3]
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem approximationError_le_of_small {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (hScalarCondition : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (hHPos2 : 0 ≤ h) (hh : h ≤ a) : hKBound6 t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold hKBound6
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTPos4.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow hScalarCondition ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul hTPos4.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh hHPos2 (Real.rpow_nonneg hTPos4.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add hTPos4]
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have b2 := mul_rpow_le_rpow_of_exponent_gap (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg hTPos4.le (-(42 : ℝ))
  linarith

theorem total_error_le_target {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hExponentEq3 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [hExponentEq3]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add hTPos4, Real.rpow_sub hTPos4, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le, mul_assoc, ← Real.rpow_add hTPos4]
    norm_num
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have b2 := mul_rpow_le_rpow_of_exponent_gap (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have hTRpowComparison := mul_rpow_le_rpow_of_exponent_gap (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end ZetaTheory.Pair
