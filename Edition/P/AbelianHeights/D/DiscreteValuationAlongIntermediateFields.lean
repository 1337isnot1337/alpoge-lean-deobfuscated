/- Reading edition
Proves that if a valuation subring restricts to a discrete valuation ring on a
finite-codimension intermediate field, it also does on every larger intermediate field,
via valuation-distinct linear independence.
-/

module
public import P.AbelianHeights.D.DerivationDenominatorReductionChain

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma mem_comap_iff_valuation_le_one (valuationRing2 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ valuationRing2.comap f ↔ valuationRing2.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma isUnit_comap_iff_valuation_eq_one (valuationRing2 : ValuationSubring N) (f : K →+* N) (b : valuationRing2.comap f) :
    IsUnit b ↔ valuationRing2.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_comap_iff_valuation_le_one valuationRing2 f _).1 (u : valuationRing2.comap f).2
    have h2 := (mem_comap_iff_valuation_le_one valuationRing2 f _).1
      ((u⁻¹ : (valuationRing2.comap f)ˣ) : valuationRing2.comap f).2
    have hmul : (u : valuationRing2.comap f) * ((u⁻¹ : (valuationRing2.comap f)ˣ) : valuationRing2.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : valuationRing2.comap f => valuationRing2.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : valuationRing2.ValueGroup) = _ := h3.symm
      _ ≤ valuationRing2.valuation (f ((u : valuationRing2.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have hbNe : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ valuationRing2.comap f := by
      rw [mem_comap_iff_valuation_le_one, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hbNe])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma exists_valuation_generator_of_comap_dvr (valuationRing2 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (valuationRing2.comap f)) :
    ∃ p : K, p ≠ 0 ∧ valuationRing2.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → valuationRing2.valuation (f c) ≤ 1 →
      ∃ m : ℕ, valuationRing2.valuation (f c) = valuationRing2.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (valuationRing2.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((mem_comap_iff_valuation_le_one valuationRing2 f _).1 π.2)
      (fun h => hπ.not_isUnit ((isUnit_comap_iff_valuation_eq_one valuationRing2 f π).2 h))
  · intro c hc hc1
    have hcMem : c ∈ valuationRing2.comap f := (mem_comap_iff_valuation_le_one valuationRing2 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, hcMem⟩ : valuationRing2.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (isUnit_comap_iff_valuation_eq_one valuationRing2 f (u : valuationRing2.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : valuationRing2.comap f => valuationRing2.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc valuationRing2.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma linearIndependent_of_distinct_valuations (valuationRing2 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      valuationRing2.valuation (algebraMap F N a * x i) = valuationRing2.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hSmulEq : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have hiMem : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, hkMem, hkMax⟩ :=
    t.exists_max_image (fun j => valuationRing2.valuation (algebraMap F N (g j) * x j)) ⟨i, hiMem⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 hkMem).2
  have hSumZero : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [hSmulEq] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have hValNe : valuationRing2.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have hValRestLt : valuationRing2.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      valuationRing2.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ hValNe (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact hkMax j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ hkMem] at hSumZero
  have := Valuation.map_add_eq_of_lt_left _ hValRestLt
  rw [hSumZero, map_zero] at this
  exact hValNe this.symm

private lemma valuation_pow_eq_of_equal_terms (valuationRing2 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : valuationRing2.valuation (algebraMap F N a * x ^ i) = valuationRing2.valuation (algebraMap F N b * x ^ (i + d))) :
    valuationRing2.valuation (x ^ d) = valuationRing2.valuation (algebraMap F N (a / b)) := by
  have hxi : valuationRing2.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : valuationRing2.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (valuationRing2.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma exists_pow_valuation_eq_base_valuation [FiniteDimensional F N] (valuationRing2 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ valuationRing2.valuation (x ^ k) = valuationRing2.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine linearIndependent_of_distinct_valuations valuationRing2 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (valuation_pow_eq_of_equal_terms valuationRing2 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (valuation_pow_eq_of_equal_terms valuationRing2 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem isDVR_comap_of_intermediate {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (valuationRing2 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (valuationRing2.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (valuationRing2.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, hpProp⟩ := exists_valuation_generator_of_comap_dvr valuationRing2 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : valuationRing2.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have hPMem : P ∈ E := hFE p.2
  have hValBound : ∀ c : F, c ≠ 0 → valuationRing2.valuation (algebraMap F N c) < 1 →
      valuationRing2.valuation (algebraMap F N c) ≤ valuationRing2.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := hpProp c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ valuationRing2.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : valuationRing2.ValueGroup, valuationRing2.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        valuationRing2.valuation (algebraMap F N a) * γ ≠ valuationRing2.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ hGammaDelta a b ha hb h
    have hva : valuationRing2.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : valuationRing2.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : valuationRing2.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra hControl4
      push Not at hControl4
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' hControl4
      exact absurd hGammaDelta (not_lt.2 this)
    have hcp := hValBound _ (div_ne_zero hb ha) hc1
    have : γ < valuationRing2.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ valuationRing2.valuation P * δ := by gcongr
        _ < valuationRing2.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set valuationRing2.ValueGroup :=
    {γ | ∃ y ∈ E, valuationRing2.valuation y = γ ∧ valuationRing2.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hsSub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, valuationRing2.valuation y = γ ∧ valuationRing2.valuation P ≤ γ ∧
        (γ : valuationRing2.ValueGroup) < 1 :=
      fun γ => hsSub γ.2
    choose y hyMem34 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine linearIndependent_of_distinct_valuations valuationRing2 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : valuationRing2.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have hValPMem : valuationRing2.valuation P ∈ T := ⟨P, hPMem, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, hPiMem, hValPi, hPLeGamma, hGammaLtOne⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, hValPMem⟩
  have hGammaNe : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ hPLeGamma) zero_le)
  have hPiNe : ϖ ≠ 0 := fun h => hGammaNe (by rw [← hValPi, h, map_zero])
  have hValLeGamma : ∀ y ∈ E, valuationRing2.valuation y < 1 → valuationRing2.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases hValLe24 : valuationRing2.valuation P ≤ valuationRing2.valuation y
    · exact hmax _ ⟨y, hy, rfl, hValLe24, hy1⟩
    · exact (lt_of_not_ge hValLe24).le.trans hPLeGamma
  have hPowLeVal : ∀ y : N, y ≠ 0 → valuationRing2.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ valuationRing2.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := exists_pow_valuation_eq_base_valuation (F := F) valuationRing2 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := hpProp a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, hScaleSpec12⟩ := exists_pow_valuation_eq_base_valuation (F := F) valuationRing2 hPiNe
    rw [map_pow, hValPi] at hScaleSpec12
    have hc1 : valuationRing2.valuation (algebraMap F N c) < 1 := by
      rw [← hScaleSpec12]
      exact pow_lt_one₀ zero_le hGammaLtOne hk'.ne'
    have hcBound := hValBound c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ valuationRing2.valuation P ^ m := by rw [hScaleSpec12]; gcongr
      _ = valuationRing2.valuation y ^ k := by rw [← hm, hya]
      _ ≤ valuationRing2.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = valuationRing2.valuation y := pow_one _
  have hValEqPow : ∀ y ∈ E, y ≠ 0 → valuationRing2.valuation y ≤ 1 → ∃ n : ℕ, valuationRing2.valuation y = γ₀ ^ n := by
    intro y hyMem34 hy0 hy1
    have hex : ∃ M : ℕ, ¬ valuationRing2.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := hPowLeVal y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hGammaNe) hGammaLtOne
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have hValLePow : valuationRing2.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm hValLePow (not_lt.1 fun hlt => ?_)
    have hDivMem : y / ϖ ^ n ∈ E := div_mem hyMem34 (pow_mem hPiMem n)
    have hyz : valuationRing2.valuation y = valuationRing2.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : valuationRing2.valuation (y / ϖ ^ n * ϖ ^ n) = valuationRing2.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hPiNe)]
      rw [map_mul, map_pow, hValPi] at h5
      exact h5.symm
    have hDivValLt : valuationRing2.valuation (y / ϖ ^ n) < 1 := by
      by_contra hControl4
      push Not at hControl4
      have : γ₀ ^ n ≤ valuationRing2.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' hControl4
      exact absurd hlt (not_lt.2 this)
    have hDivLeGamma := hValLeGamma _ hDivMem hDivValLt
    have hfin : valuationRing2.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have hPiComap : (⟨ϖ, hPiMem⟩ : E) ∈ valuationRing2.comap (algebraMap E N) :=
    (mem_comap_iff_valuation_le_one valuationRing2 _ _).2 (hValPi ▸ hGammaLtOne.le)
  set B := valuationRing2.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, hPiMem⟩, hPiComap⟩
  have hwv : valuationRing2.valuation (algebraMap E N (w : E)) = γ₀ := hValPi
  have hBValLe : ∀ b : B, valuationRing2.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (mem_comap_iff_valuation_le_one valuationRing2 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [isUnit_comap_iff_valuation_eq_one, hwv] at hu
      exact absurd hu hGammaLtOne.ne
    · by_contra hNotUnit5
      push Not at hNotUnit5
      have haValLt : valuationRing2.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (hBValLe a) (fun h => hNotUnit5.1 ((isUnit_comap_iff_valuation_eq_one valuationRing2 _ a).2 h))
      have hb1 : valuationRing2.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (hBValLe b) (fun h => hNotUnit5.2 ((isUnit_comap_iff_valuation_eq_one valuationRing2 _ b).2 h))
      have haLeGamma := hValLeGamma _ (a : E).2 haValLt
      have hb2 := hValLeGamma _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => valuationRing2.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' haLeGamma hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 hGammaNe) hGammaLtOne
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := hValEqPow _ hxE hx0 (hBValLe x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply hPiNe
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : valuationRing2.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have hValOne : valuationRing2.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ hGammaNe)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (mem_comap_iff_valuation_le_one valuationRing2 _ _).2 hValOne.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (isUnit_comap_iff_valuation_eq_one valuationRing2 _ _).2 hValOne
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem isDVR_comap_mono_intermediateField : DVRUpwardClosed := by
  intro L' N _ _ _ _ F valuationRing2 hfin hA E hFE
  exact isDVR_comap_of_intermediate F valuationRing2 hA E hFE

end ArithmeticCore.AbelianHeights2
