/- Reading edition
Constructs short nonzero elements and integral spanning tuples of nonzero ideals in a
number field with house bounded by a root of the ideal norm, yielding small-house and
small-coordinate coset representatives.
-/

module
public import Mathlib

@[expose] public section

open NumberField

namespace ZeroEstimates.Field

variable (L : Type*) [Field L] [NumberField L]

open NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory in
theorem exists_small_nonzero_mem_ideal :
    ∃ c : ℝ, 0 < c ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ α ∈ 𝔞, α ≠ 0 ∧
      ∀ w : InfinitePlace L,
        w (α : L) < c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  set V : ENNReal := volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    2 ^ Module.finrank ℝ (mixedSpace L) with hVDef2
  have hV : V ≠ ⊤ := (ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
    (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)).ne
  set lam : ℝ := V.toReal + 1 with hLamLowerBound
  have hLamPos : 0 < lam := by positivity
  refine ⟨lam ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity, fun 𝔞 hNeBot4 => ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hNeBot4)
  let J : nonZeroDivisors (Ideal (𝓞 L)) := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hNeBot4⟩
  let t : NNReal := ⟨(lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity⟩
  have ht : (t : ℝ) = lam ^ ((1 : ℝ) / Module.finrank ℚ L) *
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) :=
    Real.mul_rpow hLamPos.le hN.le
  have htd : (t : ℝ) ^ Module.finrank ℚ L = lam * Ideal.absNorm 𝔞 := by
    change ((lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L)) ^ Module.finrank ℚ L = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨_, ⟨α, hα, rfl⟩, hAlphaNeZero, hlt⟩ :=
    exists_ne_zero_mem_ideal_lt L (FractionalIdeal.mk0 L J) (f := fun _ => t) (by
      rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, mul_assoc, ← hVDef2,
        Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.coe_mul,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by
          rw [NNReal.coe_mul, NNReal.coe_pow, htd]
          exact mul_pos (by exact_mod_cast (convexBodyLTFactor_ne_zero L).bot_lt) (by positivity))]
      have h1 : (1 : ℝ) ≤ convexBodyLTFactor L := by exact_mod_cast one_le_convexBodyLTFactor L
      have hAbsNormCastEq : ((Ideal.absNorm (J : Ideal (𝓞 L)) : ℚ) : ℝ) = Ideal.absNorm 𝔞 := by
        simp [J]
      rw [hAbsNormCastEq, NNReal.coe_mul, NNReal.coe_pow, htd, hLamLowerBound]
      have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
      have h2 : (V.toReal + 1) * Ideal.absNorm 𝔞 ≤
          convexBodyLTFactor L * ((V.toReal + 1) * Ideal.absNorm 𝔞) :=
        le_mul_of_one_le_left (by positivity) h1
      nlinarith)
  refine ⟨α, hα, fun h => hAlphaNeZero (by simp [h]), fun w => ?_⟩
  rw [← ht]
  exact hlt w

theorem exists_ideal_int_spanning_tuple (𝔟 : Ideal (𝓞 L)) (hIdealNeBot9 : 𝔟 ≠ ⊥) :
    ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
      Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ := by
  let b₀ := Module.finBasisOfFinrankEq ℤ (𝓞 L) (RingOfIntegers.rank L)
  let B := Ideal.selfBasis b₀ 𝔟 hIdealNeBot9
  refine ⟨fun i => (B i : 𝓞 L), fun i => (B i).2, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (B i).2
  · intro x hx
    change ((⟨x, hx⟩ : 𝔟) : 𝓞 L) ∈ _
    rw [← B.sum_repr ⟨x, hx⟩, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Submodule.coe_smul_of_tower]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_ideal_generators_house_le (n : ℕ) :
    ∃ K : ℝ, ∀ 𝔟 : Ideal (𝓞 L), 𝔟 ≠ ⊥ → Ideal.absNorm 𝔟 ≤ n →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
  have key : ∀ 𝔟 : Ideal (𝓞 L), ∃ K : ℝ, 𝔟 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
    intro 𝔟
    by_cases hIdealNeBot9 : 𝔟 = ⊥
    · exact ⟨0, fun h => (h hIdealNeBot9).elim⟩
    obtain ⟨b, hb, hBasisProperty⟩ := exists_ideal_int_spanning_tuple L 𝔟 hIdealNeBot9
    exact ⟨∑ i, house (b i : L), fun _ => ⟨b, hb, hBasisProperty, fun i =>
      Finset.single_le_sum (f := fun i => house (b i : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ i)⟩⟩
  choose idealBound hKf using key
  obtain ⟨K, hK⟩ := ((Ideal.finite_setOfPred_absNorm_le n).image idealBound).bddAbove
  refine ⟨K, fun 𝔟 hIdealNeBot9 hn => ?_⟩
  obtain ⟨b, hb, hBasisProperty, hh⟩ := hKf 𝔟 hIdealNeBot9
  exact ⟨b, hb, hBasisProperty, fun i => (hh i).trans (hK ⟨𝔟, hn, rfl⟩)⟩

theorem absNorm_mul_le_pow_of_places_le {α : 𝓞 L} {r : ℝ}
    (hα : ∀ w : InfinitePlace L, w (α : L) ≤ r) {𝔞 𝔠 : Ideal (𝓞 L)}
    (h : Ideal.span {α} = 𝔞 * 𝔠) :
    (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 ≤ r ^ Module.finrank ℚ L := by
  have h1 : (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 =
      ∏ w : InfinitePlace L, w (α : L) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Nat.cast_mul, ← map_mul, ← h,
      Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  rw [h1, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
    (fun w _ => pow_le_pow_left₀ (apply_nonneg w _) (hα w) _)

theorem abs_basis_repr_le_norm_mul_house (y : 𝓞 L) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :
    |((RingOfIntegers.basis L).repr y i : ℝ)| ≤
      ‖LinearMap.toContinuousLinearMap ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        house (y : L) := by
  have h := (LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)).le_opNorm (canonicalEmbedding L (y : L))
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    canonicalEmbedding.integralBasis_repr_apply, integralBasis_repr_apply] at h
  simpa [house] using h

theorem exists_small_house_ideal_generators :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔞) ∧
        Submodule.span ℤ (Set.range b) = 𝔞.restrictScalars ℤ ∧
        ∀ i, house (b i : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, hc, hIdealBound⟩ := exists_small_nonzero_mem_ideal L
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨K, hK⟩ :=
    exists_ideal_generators_house_le L (⌈c ^ Module.finrank ℚ L⌉₊ ^ Module.finrank ℚ L)
  refine ⟨c * max K 1, by positivity, fun 𝔞 hNeBot4 => ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hNeBot4)
  set r := c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrd : r ^ Module.finrank ℚ L = c ^ Module.finrank ℚ L * Ideal.absNorm 𝔞 := by
    rw [hr, mul_pow, ← Real.rpow_natCast ((Ideal.absNorm 𝔞 : ℝ) ^ _), ← Real.rpow_mul hN.le,
      one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨α, hAlphaMem2, hα0, hAlphaBound⟩ := hIdealBound 𝔞 hNeBot4
  have hHouseLe2 : house (α : L) ≤ r := by
    rw [house, canonicalEmbedding.norm_le_iff]
    exact fun φ => (hAlphaBound (InfinitePlace.mk φ)).le
  obtain ⟨𝔠, hSpanFactor⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔞).mpr hAlphaMem2)
  have hnorm := absNorm_mul_le_pow_of_places_le L (fun w => (hAlphaBound w).le) hSpanFactor
  rw [hrd] at hnorm
  set k := Ideal.absNorm 𝔠 with hk
  have hKLeCPow : (k : ℝ) ≤ c ^ Module.finrank ℚ L := by
    rw [mul_comm (c ^ _)] at hnorm
    exact le_of_mul_le_mul_left hnorm hN
  have hKLeCeilCPow : k ≤ ⌈c ^ Module.finrank ℚ L⌉₊ := by exact_mod_cast hKLeCPow.trans (Nat.le_ceil _)
  have hIdealNeBot : 𝔠 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hSpanFactor
    exact hα0 hSpanFactor
  have hKNeZero : k ≠ 0 := by rwa [hk, Ne, Ideal.absNorm_eq_zero_iff]
  have hKCastNeZero : (k : 𝓞 L) ≠ 0 := by exact_mod_cast hKNeZero
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hKNeZero
  have hKMemIdeal2 : (k : 𝓞 L) ∈ 𝔠 := Ideal.absNorm_mem 𝔠
  have hka : ∀ x ∈ 𝔞, ∃ y, α * y = k * x := by
    intro x hx
    have : x * k ∈ Ideal.span {α} := hSpanFactor ▸ Ideal.mul_mem_mul hx hKMemIdeal2
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨y, by rw [mul_comm α, hy, mul_comm]⟩
  let 𝔟 : Ideal (𝓞 L) :=
    Submodule.comap (LinearMap.mulLeft (𝓞 L) α) (Ideal.span {(k : 𝓞 L)} * 𝔞)
  have hMemIdealIff : ∀ y, y ∈ 𝔟 ↔ ∃ z ∈ 𝔞, (k : 𝓞 L) * z = α * y := fun y => by
    simp only [𝔟, Submodule.mem_comap, LinearMap.mulLeft_apply, Ideal.mem_span_singleton_mul]
  have hKMemIdeal : (k : 𝓞 L) ∈ 𝔟 := (hMemIdealIff _).mpr ⟨α, hAlphaMem2, mul_comm _ _⟩
  have hIdealNeBot2 : 𝔟 ≠ ⊥ := fun h => hKCastNeZero (by rw [h] at hKMemIdeal; exact (Submodule.mem_bot _).mp hKMemIdeal)
  have hAbsNormLe : Ideal.absNorm 𝔟 ≤ ⌈c ^ Module.finrank ℚ L⌉₊ ^ Module.finrank ℚ L := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem 𝔟).mpr hKMemIdeal)
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)) k,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hKNeZero) _) h1).trans
      (Nat.pow_le_pow_left hKLeCeilCPow _)
  obtain ⟨b, hBasisK, hBasisSpec, hHouseBound7⟩ := hK 𝔟 hIdealNeBot2 hAbsNormLe
  have hab : ∀ i, ∃ a ∈ 𝔞, (k : 𝓞 L) * a = α * b i := fun i => (hMemIdealIff _).mp (hBasisK i)
  choose a hPointwise8 hak using hab
  refine ⟨a, hPointwise8, le_antisymm ?_ ?_, fun i => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hPointwise8 i
  · intro x hx
    obtain ⟨y, hy⟩ := hka x hx
    have hySpan : y ∈ Submodule.span ℤ (Set.range b) := by
      rw [hBasisSpec]
      exact (hMemIdealIff y).mpr ⟨x, hx, hy.symm⟩
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hySpan
    have hx' : (k : 𝓞 L) * x = (k : 𝓞 L) * ∑ i, m i • a i := by
      rw [← hy, ← hm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, mul_smul_comm, hak]
    rw [mul_left_cancel₀ hKCastNeZero hx']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have h1 := congrArg (fun z : 𝓞 L => (z : L)) (hak i)
    push_cast at h1
    calc house (a i : L) ≤ k * house (a i : L) := le_mul_of_one_le_left (house_nonneg _) hOneLeK
      _ = house ((α : L) * b i) := by rw [← house_nat_mul, h1]
      _ ≤ house (α : L) * house (b i : L) := house_mul_le _ _
      _ ≤ r * max K 1 := mul_le_mul hHouseLe2 ((hHouseBound7 i).trans (le_max_left _ _)) (house_nonneg _) hr0
      _ = c * max K 1 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
        rw [hr]; ring

theorem exists_small_house_rep_mod_ideal :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        house (y : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨C, hC, h1⟩ := exists_small_house_ideal_generators L
  refine ⟨Module.finrank ℚ L * C, mul_pos (by exact_mod_cast Module.finrank_pos) hC,
    fun 𝔞 hNeBot4 x => ?_⟩
  obtain ⟨b, hBasis3, hBasisProperty, hHouseBound7⟩ := h1 𝔞 hNeBot4
  have hAbsNormPos : 0 < Ideal.absNorm 𝔞 := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hAbsNormMulMemSpan : (Ideal.absNorm 𝔞 : 𝓞 L) * x ∈ Submodule.span ℤ (Set.range b) := by
    rw [hBasisProperty]
    exact 𝔞.mul_mem_right x (Ideal.absNorm_mem 𝔞)
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hAbsNormMulMemSpan
  refine ⟨x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => zsmul_mem (hBasis3 i) _
  set y := x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i with hy
  have key : (Ideal.absNorm 𝔞 : L) * (y : L) =
      ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : L) * (b i : L) := by
    have h : (Ideal.absNorm 𝔞 : 𝓞 L) * y =
        ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : 𝓞 L) * b i := by
      rw [hy, mul_sub, ← hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zsmul_eq_mul, Int.emod_def]
      push_cast
      ring
    have h' := congrArg (fun z : 𝓞 L => (z : L)) h
    push_cast at h'
    exact h'
  have hsum : house ((Ideal.absNorm 𝔞 : L) * (y : L)) ≤ ∑ _i : Fin (Module.finrank ℚ L),
      (Ideal.absNorm 𝔞 : ℝ) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) := by
    rw [key]
    refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    have h0 : 0 ≤ m i % (Ideal.absNorm 𝔞 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hAbsNormPos.ne')
    have hlt : m i % (Ideal.absNorm 𝔞 : ℤ) < Ideal.absNorm 𝔞 :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hAbsNormPos)
    have habs : ((|m i % (Ideal.absNorm 𝔞 : ℤ)| : ℤ) : ℝ) ≤ Ideal.absNorm 𝔞 := by
      rw [abs_of_nonneg h0]
      exact_mod_cast hlt.le
    exact mul_le_mul habs (hHouseBound7 i) (house_nonneg _) (Nat.cast_nonneg _)
  rw [house_nat_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN' : (0 : ℝ) < Ideal.absNorm 𝔞 := by exact_mod_cast hAbsNormPos
  refine le_of_mul_le_mul_left (hsum.trans_eq ?_) hN'
  ring

theorem exists_small_coord_rep_mod_ideal {κ : Type*} [Fintype κ] (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        ∀ j, (|ω.repr y j| : ℝ) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  obtain ⟨C, hC, h2⟩ := exists_small_house_rep_mod_ideal L
  set E : ℝ := ∑ j, ∑ i, ‖LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)‖ *
      |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| with hE
  have hENonneg : 0 ≤ E := by positivity
  refine ⟨(E + 1) * C, by positivity, fun 𝔞 hNeBot4 x => ?_⟩
  obtain ⟨y, hxy, hy⟩ := h2 𝔞 hNeBot4 x
  refine ⟨y, hxy, fun j => ?_⟩
  have hrep : ω.repr y j =
      ∑ i, (RingOfIntegers.basis L).repr y i * ω.repr (RingOfIntegers.basis L i) j := by
    conv_lhs => rw [← (RingOfIntegers.basis L).sum_repr y]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hReprBasisExpansion : (ω.repr y j : ℝ) =
      ∑ i, ((RingOfIntegers.basis L).repr y i : ℝ) * (ω.repr (RingOfIntegers.basis L i) j : ℝ) := by
    exact_mod_cast hrep
  have hj : ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| ≤ E :=
    Finset.single_le_sum (f := fun j => ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  calc |(ω.repr y j : ℝ)|
      ≤ ∑ i, |((RingOfIntegers.basis L).repr y i : ℝ)| *
          |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| := by
        rw [hReprBasisExpansion]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ ≤ ∑ i, (‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ * house (y : L)) *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_basis_repr_le_norm_mul_house L y i) (abs_nonneg _)
    _ = (∑ i, ‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|) * house (y : L) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (E + 1) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) :=
        mul_le_mul (by linarith) hy (house_nonneg _) (by positivity)
    _ = (E + 1) * C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by ring

end ZeroEstimates.Field
