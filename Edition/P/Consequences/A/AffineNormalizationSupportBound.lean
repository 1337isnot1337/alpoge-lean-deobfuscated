/- Reading edition
Collects exponential inequalities, vanishing of normalized height at infinity points, and
rescaling to affine form, combining them into a support bound for points with infinite
forward orbits.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
import P.Consequences.N.NormalizedHeightsAndPrimeSupport
import P.Consequences.A.AffineProjectiveHeightAgreement
import P.Consequences.P.ProjectiveIteratesAndCoprimeFibers

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

private theorem mul_self_le_two_pow_of_four_le {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem linear_mul_lt_two_pow {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (mul_self_le_two_pow_of_four_le (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem composite_bound_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have hAux2 : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have h1 : g + 10 ≤ G^[3] g := hG.val_add_le (hG.le_growth_iterate 2 g) hAux2
  have h2 : G (g + 10) ≤ G^[4] g := hG.growth_le_step h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.growth_le_step h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.growth_le_step (hG.le_growth_iterate 0 g)) (by norm_num)
  have h6 : g ≤ G^[5] g := hG.le_growth_iterate 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.thousand_le_iterate g)) (by norm_num)
  have hAuxBound : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.thousand_le_iterate g)) (by norm_num)
  have hGrowth : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.val_prod_le_add hAuxBound (hG.val_prod_le_add le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ hGrowth) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem normalizedHeight_eq_zero_of_second_zero {x : Fin 2 → F} (hx : x 1 = 0) : normalizedProjectiveHeight x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [normalizedProjectiveHeight, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem jointInput_le_normalized_sum {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    normalizedLogRadicalAtIntegralPlaces P a ≤ normalizedLogNormSum U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v hWitness => hU v hWitness.1 hWitness.2
  rw [normalizedLogRadicalAtIntegralPlaces, normalizedLogNormSum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at hWitness
  exact hU v hWitness.1 hWitness.2

private theorem supported_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : IsValuationCloseTo v β (c • x) ↔ IsValuationCloseTo v β x := by
  have hWitness : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [IsValuationCloseTo, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ hWitness

omit [NumberField F] in
private theorem eq_smul_affine_of_second_ne_zero {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![affineRatio x, 1] := by
  ext j
  fin_cases j
  · simp only [affineRatio, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem wandering_support_bound : PrimitivePrimeBoundReduction := by
  intro G G' hL hRoot hRootAux7 hFirstStage4 hGrowth27 hLevel4 g F _ _ hF hAuxBound17 d f α β hd hf hβ hα0 hα
    hIdentity n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, hdeg, hP⟩ := hFirstStage4 F d f β hd hIdentity
  have hf' : ProjectiveMapHeightBound (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, hSApply⟩ := hLevel4 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := composite_bound_le_lift hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, hLinearGrowth⟩ := hGrowth27 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.iterateApply α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ normalizedProjectiveHeight x := by simpa using hLinearGrowth (by omega)
  have hPowLe : ((E * (k + G g + 1) : ℕ) : ℝ) < normalizedProjectiveHeight x :=
    lt_of_lt_of_le (by exact_mod_cast linear_mul_lt_two_pow hk) hxk
  have hEBound2 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have hExponentArith : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast hEBound2
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [normalizedHeight_eq_zero_of_second_zero h] at hPowLe
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := affineRatio x
  have hUpperBound10 : ht a = normalizedProjectiveHeight x := affine_height_eq_projective_height F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.lowerTail (g + 10)).le
  have hRoot5 := (hAuxBound17 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have hDegBound : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
    linarith
  have hRootMem4 : 2 * normalizedProjectiveHeight x - G (G (g + 10)) ≤ normalizedLogRadicalAtIntegralPlaces P a := by
    have := mul_le_mul_of_nonneg_right hDegBound ((ht_nonneg a).trans_eq hUpperBound10)
    rw [hUpperBound10] at hRoot5
    linarith
  obtain ⟨T, hT, hTAux2⟩ := hRootAux7 F (f.iterateApply α) β (k + G g)
  obtain ⟨v, hva, symplecticPoly, hMem42⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (jointInput_le_normalized_sum (S ∪ T) hno).trans (normalized_log_norm_union_le S T)
    have hPowMem7 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at hPowLe hExponentArith hT hPowMem7 hsum
    linarith
  rw [Finset.mem_union, not_or] at hMem42
  have hx' : x = x 1 • ![a, 1] := eq_smul_affine_of_second_ne_zero hx1
  have hshift : ∀ s, f.iterateApply α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← iterate_apply_smul, ← hx']
    simp only [hx, iterateApply]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨hInf, hSupApply⟩ := hSApply v hMem42.1 a hva symplecticPoly
  refine ⟨v, by rw [hshift, supported_smul_iff (pow_ne_zero _ hx1)]; exact hInf, fun m hm hNonzero => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact hTAux2 v hMem42.2 m hmN hNonzero
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, supported_smul_iff (pow_ne_zero _ hx1)]
    exact hSupApply s (by omega)

end ArithmeticResults.HomogeneousMap
