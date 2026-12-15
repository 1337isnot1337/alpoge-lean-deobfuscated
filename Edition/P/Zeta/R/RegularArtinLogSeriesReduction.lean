/- Reading edition
Establishes norm and contraction properties for height-one primes in number-field
extensions and proves that the Artin log series of the regular character equals the
trivial log series upstairs.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds
public import P.Zeta.R.RelativeRationalGaloisTransfer
public import P.Zeta.R.RegularFrobeniusLocalTerm
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.RegularArtinLogSeries

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem two_le_absNorm_heightOne {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem exists_height_one_prime_comap (w : HeightOneSpectrum (𝓞 E)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal :=
  ⟨⟨w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)), Ideal.IsPrime.comap _,
    fun h => w.ne_bot (Ideal.eq_bot_of_under_eq_bot h)⟩, rfl⟩

theorem heightOne_eq_of_comap_eq {w : HeightOneSpectrum (𝓞 E)} {v v' : HeightOneSpectrum (𝓞 F)}
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem exists_absNorm_eq_pow_of_comap (w : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (v.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := two_le_absNorm_heightOne w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem cpow_neg_mul_eq_of_pow_eq (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ^ (j + 1) = b ^ (n + 1)) (s : ℂ) :
    (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) = (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
  have hR : ((j : ℝ) + 1) * Real.log a = ((n : ℝ) + 1) * Real.log b := by
    have h := congrArg (fun m : ℕ => Real.log (m : ℝ)) hab
    simp only [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hMulLogEq : ((j : ℂ) + 1) * Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      ← Complex.ofReal_log (Nat.cast_nonneg a), ← Complex.ofReal_log (Nat.cast_nonneg b)]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hBCastNeZero : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hBCastNeZero]
  congr 1
  linear_combination (-s) * hMulLogEq

theorem averageFrobeniusValue_self_one (w : HeightOneSpectrum (𝓞 E)) (k : ℕ) :
    averageFrobeniusValue (K := E) (L := E) (fun _ => (1 : ℂ)) w k = 1 := by
  have hfin := ZetaTheory.LocalFactors.GaloisTowerTools.finite_frobenius_pairs2 (K := E) (L := E) w k
  have hIdealPairsNonempty : (frobeniusPrimePairs (K := E) (L := E) w k).Nonempty := by
    refine ⟨(w.asIdeal, 1), w.isPrime, ?_, fun y => ?_⟩
    · ext x
      rw [Ideal.mem_comap]
      dsimp only
      convert Iff.rfl using 2
      exact RingOfIntegers.ext (by first | rfl | simp)
    · dsimp only
      haveI := w.isMaximal
      haveI : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
      letI : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card]
      exact sub_eq_zero.mpr (FiniteField.pow_card_pow (K := 𝓞 E ⧸ w.asIdeal) k (Ideal.Quotient.mk w.asIdeal y)).symm
  have hpos : 0 < (frobeniusPrimePairs (K := E) (L := E) w k).ncard := (Set.ncard_pos hfin).mpr hIdealPairsNonempty
  unfold averageFrobeniusValue
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

open scoped Classical in
theorem artinLogSeries_regular_eq_trivial [IsGalois F E] {s : ℂ} (hs : 1 < s.re) :
    artinLogSeries (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) s =
      artinLogSeries (K := E) (L := E) (fun _ => (1 : ℂ)) s := by
  have ht := (ZetaTheory.LocalFactors.summable_artinLogTerm (K := E) (L := E) (fun _ => (1 : ℂ)) hs).hasSum
  let below : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F) := fun w =>
    (exists_height_one_prime_comap (F := F) w).choose
  have hbelow : ∀ w : HeightOneSpectrum (𝓞 E),
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = (below w).asIdeal :=
    fun w => (exists_height_one_prime_comap (F := F) w).choose_spec
  let π : HeightOneSpectrum (𝓞 E) × ℕ → HeightOneSpectrum (𝓞 F) × ℕ := fun primePow =>
    (below primePow.1,
      Nat.log (Ideal.absNorm (below primePow.1).asIdeal) (Ideal.absNorm primePow.1.asIdeal ^ (primePow.2 + 1)) - 1)
  have key := ht.tsum_fiberwise π
  have hR : artinLogSeries (K := E) (L := E) (fun _ => (1 : ℂ)) s =
      ∑' c, ∑' b : ↑(π ⁻¹' {c}), artinLogTerm (K := E) (L := E) (fun _ => (1 : ℂ)) s b :=
    key.tsum_eq.symm
  rw [hR]
  unfold artinLogSeries
  refine tsum_congr fun c => ?_
  obtain ⟨v, n⟩ := c
  have hTwoLeAbsNorm : 2 ≤ Ideal.absNorm v.asIdeal := two_le_absNorm_heightOne v
  have hv1 : 1 < Ideal.absNorm v.asIdeal := by omega
  let F' : Set (HeightOneSpectrum (𝓞 E) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)}
  have hB : π ⁻¹' {(v, n)} = F' := by
    ext ⟨w, k⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hπ
      simp only [π, Prod.mk.injEq] at hπ
      obtain ⟨hc, hn⟩ := hπ
      have hwv : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
        rw [← hc]
        exact hbelow w
      obtain ⟨f, hf1, hf⟩ := exists_absNorm_eq_pow_of_comap w v hwv
      rw [hc, hf, ← pow_mul, Nat.log_pow hv1] at hn
      refine ⟨hwv, ?_⟩
      show Ideal.absNorm w.asIdeal ^ (k + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)
      rw [hf, ← pow_mul]
      congr 1
      have : 1 ≤ f * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · rintro ⟨hwv, hN⟩
      have hc : below w = v := heightOne_eq_of_comap_eq (hbelow w) hwv
      simp only [π, hc]
      rw [hN, Nat.log_pow hv1, Nat.add_sub_cancel]
  have hfin : F'.Finite := by
    refine ((ZetaTheory.LocalFactors.GaloisTowerTools.finite_primes_above5 E v).prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, k⟩ ⟨hwv, hN⟩
    refine ⟨hwv, ?_⟩
    obtain ⟨f, hf1, hf⟩ := exists_absNorm_eq_pow_of_comap w v hwv
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective hTwoLeAbsNorm hN
    simp only [Set.mem_Iio]
    nlinarith
  rw [tsum_subtype, hB, tsum_eq_finsum (hfin.subset Set.support_indicator_subset),
    ← finsum_mem_def]
  have hL : artinLogTerm (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0)
      s (v, n) =
      (averageFrobeniusValue (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v
        (n + 1) / ((n + 1 : ℕ) : ℂ)) *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
    simp only [artinLogTerm]
    push_cast
    ring
  rw [hL, ZetaTheory.AuxiliaryInterpolation.RegularFrobeniusLocalTerm.averageFrob_regular_div_eq_sum v (n + 1) (by omega)]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) F'
      {primePow : HeightOneSpectrum (𝓞 E) × ℕ | primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
        1 ≤ primePow.2 ∧ Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun primePow hwk => ⟨(primePow.1, primePow.2 - 1), ⟨hwk.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
      exact hwk.2.2
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
  have hIdealPairSum : (∑ᶠ (primePow : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ primePow.2 ∧
          Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ (n + 1)),
        (1 : ℂ) / (primePow.2 : ℂ)) =
      ∑ᶠ b ∈ F', (1 : ℂ) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [hIdealPairSum, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have hc := cpow_neg_mul_eq_of_pow_eq (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm v.asIdeal) b.2 n
    (two_le_absNorm_heightOne _) hTwoLeAbsNorm hb.2 s
  simp only [artinLogTerm, averageFrobeniusValue_self_one]
  rw [hc]
  push_cast
  ring

end ZetaTheory.AuxiliaryInterpolation.RegularArtinLogSeries
