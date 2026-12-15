/- Reading edition
Proves scaling invariance of support predicates, compares ratio height with normalized
projective height, bounds valuation sums and exponential arithmetic, and assembles these
into a reduction bound for preperiodic points.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem heightBounded_mono2 {g g' : ℕ} {f : ProjectiveDynamics F d} (h : ProjectiveMapHeightBound g f)
    (hg : g ≤ g') : ProjectiveMapHeightBound g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem ht_ratio_eq_normalizedHeight (x : Fin 2 → F) : ht (affineRatio x) = normalizedProjectiveHeight x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, normalizedProjectiveHeight, affineRatio, Height.logHeight₁_div_eq_logHeight, hx]

private theorem supported_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : IsValuationCloseTo v β (c • x) ↔ IsValuationCloseTo v β x := by
  simp only [IsValuationCloseTo, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem maximalSupported_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : isSimpleTargetHit v β (c • x) ↔ isSimpleTargetHit v β x := by
  simp only [isSimpleTargetHit, supported_smul_iff hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem maximal_valuation_sum_le {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    simpleZeroLogCount P a ≤ normalizedLogNormSum U := by
  rw [simpleZeroLogCount, normalizedLogNormSum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v hWitness => hU v hWitness.1 hWitness.2.1 hWitness.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem linear_mul_lt_two_pow_sub {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := sq_le_two_pow (show 4 ≤ k by omega)
  nlinarith

private theorem nested_growth_bound_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.thousand_le_iterate g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.val_add_le (hG.val_prod_le_add (le_trans (by norm_num) h₂) (hG.le_growth_iterate 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.growth_le_step h₄
  have h₆ := hG.growth_le_step h₅
  set M := G^[6] g with hM
  have hMemSpan : g ≤ M := hG.le_growth_iterate 6 g
  have hcSpec2 : G g ≤ M := hG.up (hG.growth_le_step (i := 0) le_rfl) (by norm_num)
  have hMLower5 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have hGMLe : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have hPowLe : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.twice_pow_le le_rfl (le_trans (by norm_num) hPowLe)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have hProdBound := Nat.mul_le_mul (Nat.add_le_add_right hGMLe 1) hGMLe
  nlinarith [Nat.mul_le_mul_right (M * M) hPowLe, Nat.mul_le_mul_right M hPowLe]

theorem preperiodic_reduction_bound : SimplePrimitivePrimeBoundReduction := by
  intro G G' hL hBalance hESpec hApproxOf hSL hNondegCoords hLP hPRelation g F _ _ hF local_bound d f α β hd hf hβ hα0 hfin hPrimeAux
    n hn
  classical
  obtain ⟨i, hi, s, hs, hImage13⟩ := hApproxOf F d f β hd hPrimeAux
  obtain ⟨P, Q, hsP, hComp2, hPQ, hcop⟩ := hSL F d f β i s (Finset.card_pos.1 (by omega)) hImage13
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : ProjectiveMapHeightBound (8 * g + 12) f := heightBounded_mono2 hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, hLevelAux⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig hComp2
  obtain ⟨S₂, hS₂, hPAdmissible⟩ := hPRelation (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig hComp2.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have hPhiAux2 := nested_growth_bound_le_lift hL g
  rw [← hE] at hPhiAux2
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have hConeValue : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast linear_mul_lt_two_pow_sub hConeValue
  obtain ⟨hsum, hLinearGrowth⟩ := hNondegCoords g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, hTAux2⟩ := hESpec F (f.iterateApply α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.iterateApply α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, affineRatio x = a := ⟨_, rfl⟩
  have hxa : normalizedProjectiveHeight x = ht a := by rw [← ha, ht_ratio_eq_normalizedHeight]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ hLinearGrowth (by omega)
  have hEZero : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have hApprox3 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, affineRatio, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have hRoot5 := hBalance F F P P.natDegree (G (8 * g + 12)) a hComp2.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have hdeg : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have hCount : 2 * ht a - G (G (8 * g + 12)) ≤ simpleZeroLogCount P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.lowerTail (8 * g + 12)).le
    have h₁ := (local_bound (G (8 * g + 12)) P hg₂ hPb hComp2.2.1 a hPa).2
    have hdeg : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [ht_nonneg a]
  obtain ⟨v, ⟨hva, symplecticPoly, hValNe11⟩, hWitness⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := maximal_valuation_sum_le (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := normalized_log_norm_union_le (S₁ ∪ S₂) T
    have hw₂ := normalized_log_norm_union_le S₁ S₂
    have hBetaAux8 : ht β + 1 ≤ g + 1 := by linarith
    have hNBeta := mul_le_mul_of_nonneg_left hBetaAux8 hN₀
    have hNoCurve : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at hWitness
  obtain ⟨⟨hv₁, hv₂⟩, hVZero⟩ := hWitness
  have hxs (s : ℕ) : f.iterateApply α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, affineRatio, mul_div_cancel₀ _ hx₁]
    rw [← iterate_apply_smul, hsx, ← hx, iterateApply, iterateApply, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have hInf : isSimpleTargetHit v β (f.iterateApply α (N + i)) := by
    rw [hxs, maximalSupported_smul_iff (hc i)]
    exact hPAdmissible v hv₂ a hva symplecticPoly hValNe11
  refine ⟨v, ⟨hInf.1, fun m hm hNonzero => ?_⟩, hInf⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact hTAux2 v hVZero m hmN hNonzero
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, supported_smul_iff (hc s)]
    exact (hLevelAux v hv₁ a hva symplecticPoly).2 s (by omega)

end ArithmeticResults.HomogeneousMap
