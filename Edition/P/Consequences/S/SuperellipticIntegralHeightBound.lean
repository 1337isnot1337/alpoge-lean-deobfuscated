/- Reading edition
Bounds the height of S-integral solutions of yᵐ = f(x), m ≥ 3, for monic squarefree
integral f, combining discriminant growth, local power lemmas and root height estimates.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.P.PrimeSupportUnderFieldExtension
public import P.Consequences.B.BoundedDegreeRootExtension

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuation_le_one_of_is_integral4 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuation_nat_cast_le_one (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_eval_le_one {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuation_eval_eq_valuation_sub_root {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuation_eval_le_one v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (valuation_nat_cast_le_one v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    valuation_eval_le_one v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem power_valuations_sub_root_of_pow_eq_eval {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : IsSIntegral T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : HasPowerValuationsOutside T m (x - e) := by
  intro v hWitness
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v hWitness) (valuation_le_one_of_is_integral4 v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := valuation_eval_eq_valuation_sub_root v
      (fun i => valuation_le_one_of_is_integral4 v (hp i)) (valuation_le_one_of_is_integral4 v he)
      hpe (hd v hWitness) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section EffectiveMixedShimuraModelForm

private theorem ht_sum_le_sum_add_log_two3 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

private theorem ht_nat_cast_le4 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := ht_intCast2 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem coefficient_height_sum_nonneg (f : F[X]) : 0 ≤ coefficientHeightSum f :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

private theorem ht_coeff_le_coefficient_height_sum (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ coefficientHeightSum f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => ht_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, ht_zero]
    exact coefficient_height_sum_nonneg f

private theorem ht_derivative_at_root_le {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (hOneLe67 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + coefficientHeightSum f) := by
  set H := coefficientHeightSum f
  have hH := coefficient_height_sum_nonneg f
  have hRhoHeightLe : ht ρ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (ht_sum_le_sum_add_log_two3 _ _).trans ?_
  have hCoeffHeightLe : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := ht_mul_le (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [height_algebraMap_eq, ht_pow] at h1
    have h2 := ht_mul_le (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := ht_nat_cast_le4 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := ht_coeff_le_coefficient_height_sum f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' hRhoHeightLe (ht_nonneg ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum hCoeffHeightLe).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hOneLe67
  have hkLeSq2 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have hkHLe : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right hkLeSq2 hH
  nlinarith

end EffectiveMixedShimuraModelForm

section Preliminaries9

variable {F : Type} [Field F] [NumberField F]

private theorem log_abs_discr_nonneg12 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem is_integral_of_monic_aeval_eq_zero {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (hMonic100 : f.Monic) (hdeg : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (hMonic100.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem log_discr_le_of_degree_height_bounds {lL logDiscBase h H₁ : ℝ} {n baseDeg3 B : ℕ} (hn : n ≤ B) (hd : baseDeg3 ≤ B)
    (hB : 1 ≤ B) (hLogDiscNonneg : 0 ≤ logDiscBase) (hhNonneg2 : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (hLogDiscLe2 : lL ≤ n * logDiscBase + 2 * baseDeg3 * (n : ℝ) ^ 2 * ((baseDeg3 * n + 1) * h + 1)) :
    lL ≤ B * logDiscBase + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (baseDeg3 : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * logDiscBase ≤ B * logDiscBase := mul_le_mul_of_nonneg_right hn' hLogDiscNonneg
  have h2 : 2 * baseDeg3 * (n : ℝ) ^ 2 * ((baseDeg3 * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have hBSqOne : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) hBSqOne
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem ht_le_of_two_power_differences_bound (hBound143 : SimpleExtensionDiscriminantBound) {c : ℕ → ℝ}
    (hc : ∀ D, TwoPowerDifferencesBoundAt D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (hMonic100 : f.Monic)
    (hdeg : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : IsSIntegral S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := coefficientHeightSum f with hHDef
  set logDiscr := Real.log |(discr F : ℝ)| with hLD
  set B := d * k ^ 2 with hBDef
  have hH : 0 ≤ H := coefficient_height_sum_nonneg f
  have hLogDiscrNonneg : 0 ≤ logDiscr := log_abs_discr_nonneg12 F
  have hOneLeD : 1 ≤ d := Module.finrank_pos
  have hkLeSq2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hfDegNe : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, hLOneDeg, hn₁⟩ := exists_root_extension_degree_le (f := f) (by omega)
  have hEOneRoot : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr hEOneRoot
  have hgDeg : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, hdeg, natDegree_X_sub_C]
  have hgEvalNe : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, hLTwoDeg, hn₂⟩ := exists_root_extension_degree_le (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with hEOneDef2
  have hEOneAeval : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have hETwoAeval : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have hEOneNeETwo : E₁ ≠ e₂ := by
    intro h
    apply hgEvalNe
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have hEOneIntegral : IsIntegral ℤ E₁ := is_integral_of_monic_aeval_eq_zero hMonic100 hfDegNe hint hEOneAeval
  have hETwoIntegral : IsIntegral ℤ e₂ := is_integral_of_monic_aeval_eq_zero hMonic100 hfDegNe hint hETwoAeval
  have hRankLOne : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have hRankL : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have hFLOneLe : finrank F L₁ ≤ k := hdeg ▸ hn₁
  have hLOneLLe : finrank L₁ L ≤ k := by omega
  have hRankLOneLe : finrank ℚ L₁ ≤ B := by
    rw [hRankLOne, hBDef]; exact Nat.mul_le_mul_left d (hFLOneLe.trans hkLeSq2)
  have hRankLLe : finrank ℚ L ≤ B := by
    rw [hRankL, hRankLOne, hBDef, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d hFLOneLe) hLOneLLe
  have hH₁ : 1 ≤ H + 1 := by linarith
  have heOneHeight : ht e₁ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMonic100 he₁, Real.log_two_lt_d9]
  have hEOneHeight : ht E₁ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMonic100 hEOneAeval, Real.log_two_lt_d9]
  have hETwoHeight : ht e₂ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMonic100 hETwoAeval, Real.log_two_lt_d9]
  have hDiscrLOneLe : Real.log |(discr L₁ : ℝ)| ≤ B * logDiscr + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    log_discr_le_of_degree_height_bounds (hFLOneLe.trans (hkLeSq2.trans (Nat.le_mul_of_pos_left _ hOneLeD)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 hLogDiscrNonneg (ht_nonneg _) heOneHeight hH₁
      (hBound143 F L₁ e₁ hLOneDeg)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    log_discr_le_of_degree_height_bounds (hLOneLLe.trans (hkLeSq2.trans (Nat.le_mul_of_pos_left _ hOneLeD))) hRankLOneLe hB1
      (log_abs_discr_nonneg12 L₁) (ht_nonneg _) hETwoHeight hH₁ (hBound143 L₁ L e₂ hLTwoDeg)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero hEOneAeval
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero hETwoAeval
  set T := primesAbove L S ∪ (valuationSupport d₁ ∪ valuationSupport d₂) with hT
  have hDiscrLe : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (normalized_log_norm_union_le (primesAbove L S) (valuationSupport d₁ ∪ valuationSupport d₂)).trans
      (add_le_add (normalized_log_norm_primesAbove_le S) ((normalized_log_norm_union_le _ _).trans
        (add_le_add (support_log_norm_le_twice_ht d₁) (support_log_norm_le_twice_ht d₂))))
    linarith
  have hDerivEOne := ht_derivative_at_root_le hMonic100 hdeg (by omega) hEOneAeval
  have hDerivETwo := ht_derivative_at_root_le hMonic100 hdeg (by omega) hETwoAeval
  set p := f.map (algebraMap F L)
  have hCoeffIntegral : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : IsSIntegral T (algebraMap F L x) := fun v hWitness =>
    IsSIntegral.algebraMap2 hx v fun h => hWitness (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have hYPowEq : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ valuationSupport z, v.valuation L z = 1 :=
    fun hz v hWitness => not_not.mp fun h => hWitness ((mem_valuationSupport_iff hz).mpr h)
  have hDiffEOne : HasPowerValuationsOutside T m (algebraMap F L x - E₁) :=
    power_valuations_sub_root_of_pow_eq_eval hCoeffIntegral hEOneIntegral (by rw [eval_map_algebraMap, hEOneAeval])
      (fun v hWitness => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => hWitness (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL hYPowEq
  have hDiffETwo : HasPowerValuationsOutside T m (algebraMap F L x - e₂) :=
    power_valuations_sub_root_of_pow_eq_eval hCoeffIntegral hETwoIntegral (by rw [eval_map_algebraMap, hETwoAeval])
      (fun v hWitness => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => hWitness (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL hYPowEq
  have hNotRoot : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at hYPowEq
    exact hyL (pow_eq_zero_iff'.mp hYPowEq).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm hEOneIntegral hETwoIntegral hEOneNeETwo hxL
    (hNotRoot hEOneAeval) (hNotRoot hETwoAeval) hDiffEOne hDiffETwo
  rw [height_algebraMap_eq] at htwo
  refine ⟨finrank ℚ L, hRankLLe, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + normalizedLogNormSum T
  have hQNonneg : 0 ≤ Q := by
    have := normalized_log_norm_nonneg T
    have := log_abs_discr_nonneg12 L
    have := ht_nonneg E₁
    have := ht_nonneg e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hkSqLeB : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ hOneLeD
    exact_mod_cast this
  have hBLePow : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have hBSqLe : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hBFifthLe : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := normalized_log_norm_nonneg S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + logDiscr + normalizedLogNormSum S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * logDiscr + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left hDiscrLOneLe (by positivity)
    have h2 : (B : ℝ) ^ 2 * logDiscr ≤ B ^ 6 * logDiscr := mul_le_mul_of_nonneg_right hBSqLe hLogDiscrNonneg
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right hBFifthLe (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (hkSqLeB.trans hBLePow) (by linarith)
    have h5 : normalizedLogNormSum S ≤ B ^ 6 * normalizedLogNormSum S := le_mul_of_one_le_left hN (hB'.trans hBLePow)
    have hOneLeBPow : (1 : ℝ) ≤ B ^ 6 := hB'.trans hBLePow
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) hQNonneg
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end Preliminaries9

theorem superelliptic_height_bound : SuperellipticOfTwoPowerDifferences := by
  intro hBound143 hExists d k hk
  choose c hc using hExists
  refine ⟨(∑ j ∈ Finset.range (d * k ^ 2 + 1), |c j|) * (30 * ((d * k ^ 2 : ℕ) : ℝ) ^ 6) + 1, ?_⟩
  intro F _ _ hF f hMonic100 hdeg hsq hint S m x y hm hx _ hxy
  subst hF
  set R := 1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| + normalizedLogNormSum S
  have hR : 1 ≤ R := by
    have := coefficient_height_sum_nonneg f
    have := log_abs_discr_nonneg12 F
    have := normalized_log_norm_nonneg S
    linarith
  have hC : 0 ≤ (∑ j ∈ Finset.range (finrank ℚ F * k ^ 2 + 1), |c j|) *
      (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have hfRoot : aeval x f = 0 := by
      have hThreeLeM : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := height_root_le_poly_height_add_log_two (L := F) hMonic100 hfRoot
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, log_abs_discr_nonneg12 F, normalized_log_norm_nonneg S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := ht_le_of_two_power_differences_bound hBound143 hc hk hMonic100 hdeg hsq hint S hm hx hy hxy
    have hCoeffLe : |c D| ≤ ∑ j ∈ Finset.range (finrank ℚ F * k ^ 2 + 1), |c j| :=
      Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have hConstNonneg : 0 ≤ 30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ (∑ j ∈ Finset.range (finrank ℚ F * k ^ 2 + 1), |c j|) *
          (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 * R) :=
        mul_le_mul_of_nonneg_right hCoeffLe hConstNonneg
      _ ≤ _ := by nlinarith

end ArithmeticResults
