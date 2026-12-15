/- Reading edition
Constructs a uniformizer of a prime ideal avoiding the other primes above P, shows its
norm has p-adic valuation equal to the residue degree, and computes a Frobenius lift
relation as degree times dimension.
-/

module
public import P.AuxiliaryBounds.S.ScalarStableSubobjectDescent
public import P.ZeroEstimates.P.PrimePlaceFactorSystem
public import P.ZeroEstimates.I.IdempotentSplittingDistributivity
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.AuxiliaryBounds.L.LocalDefectOfScalarMatrices
public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.UniformizerFrobenius
open AuxiliaryTheory

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem exists_uniformizer_avoiding_primes2 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (hValEq14 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ ideal2 : Ideal (𝓞 L), ideal2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ 𝔓 → a ∉ ideal2 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (hValEq14 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (hValEq14 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (hkAux4 2)
  have hNotMemSq2 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have hOneLeA3 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => hNotMemSq2 (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, hOneLeA3, hNotMemSq2, ?_⟩
  · have h1 := (hValEq14 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => hNotMemSq2 ((hValEq14 _ ha0 2).2 h)
    omega
  · intro ideal2 hIdeal hp' _hne hmem
    have he : ε 2 ∈ ideal2 := Ideal.pow_le_self two_ne_zero (hε0 2 ideal2 hIdeal hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ ideal2 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact ideal2.add_mem (ideal2.sub_mem hmem (ideal2.mul_mem_left _ he)) he
    exact hIdeal.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem padicValInt_norm_uniformizer_eq {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (hOneLeA3 : a ∈ 𝔓) (hNotMemSq2 : a ∉ 𝔓 ^ 2)
    (hNotMemOther : ∀ ideal2 : Ideal (𝓞 L), ideal2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ 𝔓 → a ∉ ideal2) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hOneLeA3)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra hNonzero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    have hIm : I ≤ m := le_sup_left.trans hle
    have hPMemM : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hMulILeI : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (hMulILeI haI)
    by_cases hMEq7 : m = 𝔓
    · rw [hMEq7] at hIm
      exact hNotMemSq2 (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact hNotMemOther m hm.isPrime hPMemM hMEq7 ham
  have hAbsNormNeZero : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 hAbsNormNeZero
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, hAddEq⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [hAddEq, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hAbsNormNeZero, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : Place2 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (placeData : ScalarStableDescent (h.A.pl p.1.P).T h.ω p.1.P p.1.kernelIdeal2 u f)

include placeData in
theorem frobeniusLift_rel_eq_degree_mul_dim (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.placeImage p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.scale2 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * FiniteRankModel.size2 S) := by
  classical
  haveI : p.1.kernelIdeal2.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.isPadicScaling p.1.P := h.isPadicScaling_place p.1.P
  have hε' : IsApproxIdempotentSeq (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, hOneLeA3, hNotMemSq2, hNotMemOther⟩ :=
    exists_uniformizer_avoiding_primes2 (P := p.1.P) p.1.kernelIdeal2 placeData.val placeData.basePlace placeData.proj4 ε hkAux4 hε0
  have hnorm := padicValInt_norm_uniformizer_eq (P := p.1.P) p.1.kernelIdeal2 hcard a ha0 hOneLeA3 hNotMemSq2 hNotMemOther
  have haCastNeZero : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have hNormSpec := h.local_defect_scalar_matrix p.1.P S a ha0
  rw [hnorm] at hNormSpec
  unfold ArithmeticModel.localMapDefect at hNormSpec
  rw [← h.e_map_toF, Ext.toF_smul_one, h.map_smul_one_eq_self S haCastNeZero] at hNormSpec
  have hPure := (h.A.pure2 p.1.P (h.e κ S)).1
  have hBs := h.scalarStable_frobeniusLift p.1.P S
  have hUAtKappa := idempotentFamily_sat_and_invariant (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have hUPrimeAtKappa := idempotentFamily_sat_and_invariant (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := idempotentFamily_sup_inf_compl (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.placeImage p.1.P (h.e κ S) = B at hNormSpec hPure hBs ⊢
  have hRelBEq : (h.A.pl p.1.P).T.rel B (regSmul (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S) := hNormSpec
  have hInfBUMem : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem hPure.1 hUAtKappa.1.1
  have hInfBUPrimeMem : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem hPure.1 hUPrimeAtKappa.1.1
  have hInfBUValid : (h.A.pl p.1.P).T.isIntegralSaturated (B ⊓ u κ) := hPure.inf2 hUAtKappa.1
  have hX : regSmul (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) := by
    have e := regSmul_eq_tensorPow_val_on_factor (h.A.pl p.1.P).T h.ω hT hε p.1.kernelIdeal2 placeData.val placeData.basePlace placeData.proj4 hkAux4 hε0 hu
      (B ⊓ u κ) hInfBUMem (scalarStable_inf hBs hUAtKappa.2) 0
      (by rw [neg_zero, Closed2.shift_zero hUAtKappa.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : regSmul (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    regSmul_eq_self_on_compl_factor (h.A.pl p.1.P).T h.ω hT hε p.1.kernelIdeal2 hkAux4 hε0 hu' (B ⊓ u' κ) hInfBUPrimeMem
      (scalarStable_inf hBs hUPrimeAtKappa.2) 0 (by rw [neg_zero, Closed2.shift_zero hUPrimeAtKappa.1.1]; exact inf_le_right) a hNotMemOther
  have hsplit := eq_sup_inf_complementary_projections (h.A.pl p.1.P).T h.ω hT hε hu hu' B hPure.1 hBs hPure.2.1
  have hSupDecomp : regSmul (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : regSmul (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        regSmul (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ regSmul (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      SubmoduleModel.Sub.map_sup2 _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [hSupDecomp] at hRelBEq
  have hTensorPowLeInf : (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.pow_le_pow_of_le 1 zero_le_one _ hInfBUMem
  have hSupMem : (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.tensorPow_mem 1 _ hInfBUMem) hInfBUPrimeMem
  have hSupProperty : IsScalarInvariant (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← hSupDecomp]
    exact scalarStable_matrixMap _ hBs
  have hSupLePow : (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (hTensorPowLeInf.trans inf_le_left) inf_le_left).trans hPure.2.1
  have hrel := rel_eq_add_inf_idempotent (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ hPure.1 hBs hPure.2.1 hSupMem hSupProperty hSupLePow
  have hm1 : ((h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (hTensorPowLeInf.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have hSupInfUPrime : ((h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (hTensorPowLeInf.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, hSupInfUPrime, MeasuredSystem2.rel_self, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.scale2 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.scale2 1 (B ⊓ u κ)) := by
    apply MeasuredSystem2.rel_eq_of_inf_eq
    rw [inf_eq_right.2 hTensorPowLeInf]
    apply le_antisymm
    · rw [← hInfBUValid.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((Closed2.shift_le_shift_iff 1 hUAtKappa.1.1 Closed2.base_pow_mem_closed).2 hUAtKappa.1.2.1)
    · exact le_inf hTensorPowLeInf ((Closed2.shift_le_shift_iff 1 hInfBUMem hUAtKappa.1.1).2 inf_le_right)
  rw [hcong, ← hrel, hRelBEq, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end ZeroEstimates.Field.UniformizerFrobenius
