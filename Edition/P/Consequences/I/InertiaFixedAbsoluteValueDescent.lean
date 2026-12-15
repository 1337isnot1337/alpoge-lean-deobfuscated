/- Reading edition
Shows that an element fixed by the specified inertia action in a finite normal extension
has the same absolute value as an element of the intermediate field.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField

private theorem exists_base_valuation_of_inertia_fixed {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] (Q : HeightOneSpectrum (𝓞 L))
    (y : L) (hy : ∀ σ : L ≃ₐ[K] L, (∀ b : 𝓞 L, Q.valuation L (σ b - b) < 1) → σ y = y) :
    ∃ k : K, Q.valuation L (algebraMap K L k) = Q.valuation L y := by
  classical
  let G := L ≃ₐ[K] L
  let H : Subgroup G := Q.asIdeal.inertia G
  let E : IntermediateField K L := FixedPoints.intermediateField H
  have hP3 : y ∈ E := by
    intro σ
    apply hy σ.1
    intro b
    have hb : σ.1 • b - b ∈ Q.asIdeal := σ.2 b
    have := (Q.valuation_lt_one_iff_mem (K := L) (σ.1 • b - b)).mpr hb
    convert this using 2
    rfl
  have hQ : Q.asIdeal ≠ ⊥ := Q.ne_bot
  let PolynomialNormalForm : HeightOneSpectrum (𝓞 E) :=
    ⟨Q.asIdeal.under (𝓞 E), inferInstance, Ideal.under_ne_bot (𝓞 E) hQ⟩
  let structureProperties : HeightOneSpectrum (𝓞 K) :=
    ⟨Q.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) hQ⟩
  have hGalois : IsGaloisGroup H (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  have htop : Q.asIdeal.inertia H = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro h x
    exact h.2 x
  have hCardIcc := Ideal.card_inertia_eq_ramificationIdxIn (G := G) structureProperties.asIdeal Q.asIdeal
  have hCardE := Ideal.card_inertia_eq_ramificationIdxIn (G := H) PolynomialNormalForm.asIdeal Q.asIdeal
  rw [htop, Subgroup.card_top] at hCardE
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx structureProperties.asIdeal Q.asIdeal G] at hCardIcc
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx PolynomialNormalForm.asIdeal Q.asIdeal H] at hCardE
  have heBound := Ideal.ramificationIdx'_eq_ramificationIdx structureProperties.asIdeal Q.asIdeal structureProperties.ne_bot
  have heE := Ideal.ramificationIdx'_eq_ramificationIdx PolynomialNormalForm.asIdeal Q.asIdeal PolynomialNormalForm.ne_bot
  obtain ⟨k, hk⟩ := structureProperties.valuation_surjective K (PolynomialNormalForm.valuation E ⟨y, hP3⟩)
  refine ⟨k, ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver L structureProperties Q k, hk, heBound, ← hCardIcc,
    show Nat.card ↥(Ideal.inertia G Q.asIdeal) = PolynomialNormalForm.asIdeal.ramificationIdx' Q.asIdeal from
      hCardE.trans heE.symm, HeightOneSpectrum.valuation_liesOver L PolynomialNormalForm Q]
  rfl

private theorem inertia_sub_lt_one_of_valuation_le_one {K L : Type} [Field K] [Field L] [NumberField L]
    [Algebra K L] (Q : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L)
    (hσ : ∀ b : 𝓞 L, Q.valuation L (σ b - b) < 1) (z : L) (hz : Q.valuation L z ≤ 1) :
    Q.valuation L (σ z - z) < 1 := by
  classical
  have hBase4 : ∀ s : 𝓞 L, s ∉ Q.asIdeal → Q.valuation L (s : L) = 1 ∧
      Q.valuation L (σ (s : L)) = 1 := by
    intro s hs
    have h1 : Q.valuation L (s : L) = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem Q).2 hs
    refine ⟨h1, ?_⟩
    have h2 := hσ s
    replace h2 : Q.valuation L (σ (s : L) - s) < Q.valuation L (s : L) := by rw [h1]; exact h2
    have : σ (s : L) = s + (σ (s : L) - s) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ h2, h1]
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s : 𝓞 L, s ∉ Q.asIdeal ∧ z = (a : L) / s := by
    obtain ⟨n, d, h | h⟩ := Q.exists_primeCompl_mul_eq_or_mul_eq z
    · have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have hdNonneg : ((d : 𝓞 L) : L) ≠ 0 := by
        intro h0
        exact hd (by rw [show (d : 𝓞 L) = 0 from by exact_mod_cast h0]; exact Q.asIdeal.zero_mem)
      refine ⟨n, d, hd, ?_⟩
      rw [eq_div_iff hdNonneg]
      exact h
    · have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have hWeightEq : Q.valuation L (algebraMap (𝓞 L) L d) = 1 :=
        (HeightOneSpectrum.valuation_eq_one_iff_notMem Q).2 hd
      have hn : n ∉ Q.asIdeal := by
        intro hn
        have hlt : Q.valuation L (algebraMap (𝓞 L) L n) < 1 :=
          (HeightOneSpectrum.valuation_lt_one_iff_mem Q n).2 hn
        have := congrArg (Q.valuation L) h
        rw [map_mul, hWeightEq] at this
        have : Q.valuation L z * Q.valuation L (algebraMap (𝓞 L) L n) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hz) hlt
        simp_all
      have hnNonneg : ((n : 𝓞 L) : L) ≠ 0 := by
        intro h0
        exact hn (by rw [show (n : 𝓞 L) = 0 from by exact_mod_cast h0]; exact Q.asIdeal.zero_mem)
      refine ⟨d, n, hn, ?_⟩
      rw [eq_div_iff hnNonneg]
      exact h
  obtain ⟨hs1, hSqrtLe4⟩ := hBase4 s hs
  have hs0 : ((s : 𝓞 L) : L) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  have hSigmaSNe : σ ((s : 𝓞 L) : L) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hSqrtLe4; exact zero_ne_one hSqrtLe4
  have ha : Q.valuation L (a : L) ≤ 1 := by
    simpa using HeightOneSpectrum.valuation_le_one (K := L) Q a
  have hAux : σ ((a : L) / s) - (a : L) / s =
      ((σ (a : L) - a) * s - a * (σ (s : L) - s)) / (s * σ (s : L)) := by
    rw [map_div₀]
    field_simp
    ring
  rw [hAux, map_div₀, map_mul, hs1, hSqrtLe4, mul_one, div_one]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hs1, mul_one]; exact hσ a
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) (hσ s)

private theorem nonarchimedean_le_one_of_integral {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hna : IsNonarchimedean v) {x : L} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hpPow, hpx⟩ := hx
  have hint : ∀ c : ℤ, v (c : L) ≤ 1 := fun c =>
    IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => AbsoluteValue.map_neg v a)
      hna (n := c)
  conv_lhs at hpx => rw [hpPow.as_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpx
  simp only [algebraMap_int_eq, eq_intCast] at hpx
  have hnNonneg : p.natDegree ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have hsum : x ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * x ^ i := by
    linear_combination hpx
  have hNonzero : (Finset.range p.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hnNonneg
  have hle : v (∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * x ^ i) ≤
      v x ^ (p.natDegree - 1) := by
    refine (hna.apply_sum_le_sup hNonzero).trans (Finset.sup'_le _ _ fun i hi => ?_)
    rw [map_mul, map_pow]
    have hi' : i ≤ p.natDegree - 1 := by simp at hi; omega
    calc v (p.coeff i : L) * v x ^ i ≤ 1 * v x ^ (p.natDegree - 1) :=
          mul_le_mul (hint _) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = v x ^ (p.natDegree - 1) := one_mul _
  have h1 : v x ^ p.natDegree ≤ v x ^ (p.natDegree - 1) := by
    rw [← map_pow, hsum, AbsoluteValue.map_neg]
    exact hle
  have h2 : v x ^ (p.natDegree - 1) < v x ^ p.natDegree := pow_lt_pow_right₀ hlt (by omega)
  linarith

private theorem exists_prime_matching_absolute_value {L : Type} [Field L] [NumberField L]
    (v : AbsoluteValue L ℝ) (hna : IsNonarchimedean v) (b₀ : 𝓞 L) (hb₀ : b₀ ≠ 0)
    (hbZero : v (b₀ : L) < 1) :
    ∃ Q : HeightOneSpectrum (𝓞 L), (∀ z : L, v z ≤ 1 ↔ Q.valuation L z ≤ 1) ∧
      (∀ z : L, v z < 1 ↔ Q.valuation L z < 1) ∧
      ∀ a b : L, Q.valuation L a = Q.valuation L b → v a = v b := by
  have hint : ∀ b : 𝓞 L, v (algebraMap (𝓞 L) L b) ≤ 1 := fun b =>
    nonarchimedean_le_one_of_integral v hna b.isIntegral_coe
  let I : Ideal (𝓞 L) :=
    { carrier := {b | v (algebraMap (𝓞 L) L b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact lt_of_le_of_lt (hna _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        calc v (algebraMap (𝓞 L) L c) * v (algebraMap (𝓞 L) L b)
            ≤ 1 * v (algebraMap (𝓞 L) L b) := by gcongr; exact hint c
          _ < 1 := by simpa using hb }
  have hIp : I.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ideal.ne_top_iff_one]
      change ¬ v (algebraMap (𝓞 L) L 1) < 1
      simp
    · have hab' : v (algebraMap (𝓞 L) L a) * v (algebraMap (𝓞 L) L b) < 1 := by
        have : v (algebraMap (𝓞 L) L (a * b)) < 1 := hab
        simpa [map_mul] using this
      change v (algebraMap (𝓞 L) L a) < 1 ∨ v (algebraMap (𝓞 L) L b) < 1
      by_contra h
      push Not at h
      nlinarith [h.1, h.2]
  have hINeBot : I ≠ ⊥ := by
    intro h
    have hmem : b₀ ∈ I := hbZero
    rw [h, Ideal.mem_bot] at hmem
    exact hb₀ hmem
  let Q : HeightOneSpectrum (𝓞 L) := ⟨I, hIp, hINeBot⟩
  have degree_blockSum_ge : ∀ x : L, (v x < 1 ∧ Q.valuation L x < 1) ∨ (v x = 1 ∧ Q.valuation L x = 1) ∨
      (1 < v x ∧ 1 < Q.valuation L x) := by
    intro x
    obtain ⟨n, d, h | h⟩ := Q.exists_primeCompl_mul_eq_or_mul_eq x
    all_goals
      have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have hMulAux : v (algebraMap (𝓞 L) L d) = 1 := le_antisymm (hint _) (not_lt.mp hd)
      have hQAux : Q.valuation L (algebraMap (𝓞 L) L d) = 1 :=
        (Q.valuation_eq_one_iff_notMem).2 hd
    · have hvx : v x = v (algebraMap _ L n) := by rw [← h, map_mul, hMulAux, mul_one]
      have hQx : Q.valuation L x = Q.valuation L (algebraMap _ L n) := by
        rw [← h, map_mul, hQAux, mul_one]
      by_cases hn : n ∈ Q.asIdeal
      · left
        exact ⟨hvx ▸ hn, hQx ▸ (Q.valuation_lt_one_iff_mem n).2 hn⟩
      · right; left
        exact ⟨hvx ▸ le_antisymm (hint n) (not_lt.mp hn),
          hQx ▸ (Q.valuation_eq_one_iff_notMem).2 hn⟩
    · have hvx : v x * v (algebraMap _ L n) = 1 := by rw [← map_mul, h, hMulAux]
      have hQx : Q.valuation L x * Q.valuation L (algebraMap _ L n) = 1 := by
        rw [← map_mul, h, hQAux]
      by_cases hn : n ∈ Q.asIdeal
      · right; right
        have h1 : v (algebraMap _ L n) < 1 := hn
        have h2 : Q.valuation L (algebraMap _ L n) < 1 := (Q.valuation_lt_one_iff_mem n).2 hn
        have h0 : 0 ≤ v (algebraMap _ L n) := AbsoluteValue.nonneg _ _
        constructor
        · by_contra hle
          push Not at hle
          nlinarith
        · by_contra hle
          push Not at hle
          have := mul_le_mul' hle (le_refl (Q.valuation L (algebraMap _ L n)))
          rw [hQx, one_mul] at this
          exact absurd (lt_of_le_of_lt this h2) (lt_irrefl 1)
      · right; left
        have h1 : v (algebraMap _ L n) = 1 := le_antisymm (hint n) (not_lt.mp hn)
        have h2 := (Q.valuation_eq_one_iff_notMem (K := L)).2 hn
        rw [h1, mul_one] at hvx
        rw [h2, mul_one] at hQx
        exact ⟨hvx, hQx⟩
  refine ⟨Q, fun z => ?_, fun z => ?_, fun a b hab => ?_⟩
  · rcases degree_blockSum_ge z with h | h | h
    · exact ⟨fun _ => h.2.le, fun _ => h.1.le⟩
    · exact ⟨fun _ => h.2.le, fun _ => h.1.le⟩
    · exact ⟨fun h' => absurd h' (not_le.mpr h.1), fun h' => absurd h' (not_le.mpr h.2)⟩
  · rcases degree_blockSum_ge z with h | h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun h' => absurd h.1 h'.ne, fun h' => absurd h.2 h'.ne⟩
    · exact ⟨fun h' => absurd h' (not_lt.mpr h.1.le), fun h' => absurd h' (not_lt.mpr h.2.le)⟩
  · by_cases hb : b = 0
    · subst hb
      rw [map_zero, Valuation.zero_iff] at hab
      simp [hab]
    · have h1 : Q.valuation L (a / b) = 1 := by
        rw [map_div₀, hab, div_self]
        exact (Valuation.ne_zero_iff _).2 hb
      rcases degree_blockSum_ge (a / b) with h | h | h
      · exact absurd h.2 (by rw [h1]; exact lt_irrefl 1)
      · have h' := h.1
        rw [map_div₀, div_eq_one_iff_eq (AbsoluteValue.pos v hb).ne'] at h'
        exact h'
      · exact absurd h.2 (by rw [h1]; exact lt_irrefl 1)

public theorem exists_base_abs_of_inertia_fixed {F : Type} [Field F] [NumberField F]
    (K N : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hN : FiniteDimensional F N) (hN' : Normal F N) (hKN : K ≤ N)
    (hWitness : IsDecompositionData w v D) (y : AlgebraicClosure F) (hy : y ∈ N)
    (hfix : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, τ ∈ K.fixingSubgroup →
      (∀ z ∈ N, v z ≤ 1 → v (τ z - z) < 1) → τ y = y) :
    ∃ k ∈ K, v y = v k := by
  classical
  have : NumberField N := NumberField.of_module_finite F N
  have : IsGalois F N := ⟨⟩
  set K' : IntermediateField F N := IntermediateField.restrict hKN with hK'
  have : IsGalois K' N := IsGalois.tower_top_of_isGalois F K' N
  have : NumberField K' := NumberField.of_module_finite F K'
  let infinitePlace_natCast2 : AbsoluteValue N ℝ := v.comp (f := algebraMap N (AlgebraicClosure F))
    (algebraMap N (AlgebraicClosure F)).injective
  have hV5 : ∀ z : N, infinitePlace_natCast2 z = v (z : AlgebraicClosure F) := fun z => rfl
  have hna : IsNonarchimedean infinitePlace_natCast2 := fun a b => by
    simpa [hV5] using hWitness.1 (a : AlgebraicClosure F) b
  obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  let b₀ : 𝓞 N := algebraMap (𝓞 F) (𝓞 N) π
  have hb₀ : b₀ ≠ 0 := by
    simpa [b₀] using hPiNeZero
  have hbZero : infinitePlace_natCast2 (b₀ : N) < 1 := by
    have hcoe : ((b₀ : N) : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) (π : F) :=
      rfl
    rw [hV5, hcoe, hWitness.2.2.1 _ (by exact_mod_cast hPiNeZero)]
    have hValEq : projectiveVanishingOrder w (π : F) = 1 := by
      simp [projectiveVanishingOrder, HeightOneSpectrum.valuation_of_algebraMap, hπ]
    rw [hValEq, zpow_neg_one]
    have h1 : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨Q, h1, h2, h3⟩ := exists_prime_matching_absolute_value infinitePlace_natCast2 hna b₀ hb₀ hbZero
  have hlift : ∀ σ : N ≃ₐ[K'] N, (∀ b : 𝓞 N, Q.valuation N (σ b - b) < 1) →
      σ ⟨y, hy⟩ = ⟨y, hy⟩ := by
    intro σ hσ
    let τ := (σ.restrictScalars F).liftNormal (AlgebraicClosure F)
    have hτ : ∀ z : N, τ (z : AlgebraicClosure F) = (σ z : AlgebraicClosure F) := fun z =>
      AlgEquiv.liftNormal_commutes (σ.restrictScalars F) (AlgebraicClosure F) z
    have hAlgIndep8 : τ ∈ K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hmem : (⟨x, hKN hx⟩ : N) ∈ K' := (IntermediateField.mem_restrict hKN _).2 hx
      have := σ.commutes (⟨⟨x, hKN hx⟩, hmem⟩ : K')
      have h := hτ ⟨x, hKN hx⟩
      rw [show (algebraMap K' N ⟨⟨x, hKN hx⟩, hmem⟩) = ⟨x, hKN hx⟩ from rfl] at this
      rw [this] at h
      exact h
    have hTauMem : ∀ z ∈ N, v z ≤ 1 → v (τ z - z) < 1 := by
      intro z hz hzAux2
      have hLt : Q.valuation N (⟨z, hz⟩ : N) ≤ 1 := (h1 _).1 hzAux2
      have := (h2 _).2 (inertia_sub_lt_one_of_valuation_le_one Q σ hσ _ hLt)
      rw [hV5] at this
      have h := hτ ⟨z, hz⟩
      simp only at h
      rw [h]
      simpa using this
    have hFixed12 := hfix τ hAlgIndep8 hTauMem
    apply Subtype.ext
    have h := hτ ⟨y, hy⟩
    simp only at h
    rw [← h]
    exact hFixed12
  obtain ⟨k', hk'⟩ := exists_base_valuation_of_inertia_fixed Q ⟨y, hy⟩ hlift
  refine ⟨((k' : N) : AlgebraicClosure F), ?_, ?_⟩
  · exact (IntermediateField.mem_restrict hKN _).1 k'.2
  · have := h3 _ _ hk'.symm
    rw [hV5, hV5] at this
    exact this

end ArithmeticResults
