/- Reading edition
Transports a prime valuation of a number field to its complex image, relates it to
integrality over cyclotomic integers, shows 6p is not in a prime above l, and builds
matrix families with compatibility.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3
public import P.Consequences.F.FinitePlaceValuationToNNRealPart3
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

noncomputable def transportedValuation {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma rangeRestrict_symm_apply_self {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma transportedValuation_apply {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    transportedValuation ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
  change WithZeroMulInt.toNNReal (e := 2) two_ne_zero
    (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩)) = _
  rw [rangeRestrict_symm_apply_self]

private lemma root_of_unity_is_primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (rootOfUnity p) p := by
  have hPowBound8 : ∀ l : ℕ, rootOfUnity p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hPowBound8, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hPowBound8, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

theorem transportedValuation_le_one_iff {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    transportedValuation ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := by
  rw [transportedValuation_apply]
  exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two

theorem transportedValuation_extends {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) :
    ValuationExtendsPrimeOrder ιM w' ιM.fieldRange ιM.mem_fieldRange_self (transportedValuation ιM w') := by
  intro x hx
  rw [transportedValuation_apply]
  apply NNReal.coe_injective
  rw [finite_place_to_nnreal_of_ne_zero w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]

theorem exists_integral_subring_valuation {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = rootOfUnity p) :
    (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ ∃ A : Subring ℂ, (cyclotomicIntegers p : Set ℂ) ⊆ A ∧
      (∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A) ∧
      ∀ z ∈ A, ∃ h : z ∈ ιM.fieldRange, transportedValuation ιM w' ⟨z, h⟩ ≤ 1 := by
  obtain ⟨hZetaMem2, hZeta7⟩ := hζ
  have hPowBound8 : hZetaMem2 ^ p = 1 :=
    ιM.injective (by rw [map_pow, hZeta7, (root_of_unity_is_primitive p).pow_eq_one, map_one])
  refine ⟨⟨hZetaMem2, IsPrimitiveRoot.of_map_of_injective (f := ιM)
    (by rw [hZeta7]; exact root_of_unity_is_primitive p) ιM.injective⟩,
    (transportedValuation ιM w').integer.map ιM.fieldRange.subtype, ?_, ?_, ?_⟩
  · have hZetaAux11 : w'.valuation M hZetaMem2 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, hPowBound8, map_one])
    have hmem : rootOfUnity p ∈ (transportedValuation ιM w').integer.map ιM.fieldRange.subtype :=
      Subring.mem_map.2 ⟨⟨ιM hZetaMem2, ιM.mem_fieldRange_self hZetaMem2⟩,
        (transportedValuation_le_one_iff ιM w' hZetaMem2).2 hZetaAux11, hZeta7⟩
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  · intro x hx
    exact Subring.mem_map.2 ⟨⟨ιM x, ιM.mem_fieldRange_self x⟩, (transportedValuation_le_one_iff ιM w' x).2 hx, rfl⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩

theorem six_mul_prime_not_mem_ideal {K L M : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [Field M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with h6 | hpd
    · have := Nat.le_of_dvd (by norm_num) h6
      interval_cases l
      · norm_num at h6
      · norm_num at hl
    · exact hLogHeight2 ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

theorem exists_compatible_matrix_family {p : ℕ} [Fact p.Prime] (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hXZero2 : IsMobiusTransform X₀ τ₁ τ₂) (K₀ : ℕ)
    (hSetProp : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → IsSmallModularWitness ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = K₀ ∧
      ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s := by
  have hXZeroNe3 : X₀ ≠ 0 := by
    rintro rfl
    simp [IsMobiusTransform] at hXZero2
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' hXZeroNe3
  refine ⟨(Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀, ?_, fun X hX => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  rw [Finset.mem_Icc] at hk
  refine ⟨hSetProp k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    have : (0 : ℤ) < k := by exact_mod_cast hk.1
    exact mul_pos (pow_pos this 2) hXZero2.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℂ) * hXZero2.2
  · rw [Finset.mem_image]
    rintro ⟨k', hk', h⟩
    rw [Finset.mem_Icc] at hk'
    have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h' with h'' | h''
    · omega
    · exact hXZeroNe3 h''

end ArithmeticResults
