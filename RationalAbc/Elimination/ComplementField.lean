import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.Ring

/-!
# Passing to the fraction field in the retained variables

Project 11, P.M90908. Original mathematics by Alpöge–Anonymous–Claude.
The variables in the image of f remain indeterminates. A nonzero
polynomial in the complementary variables becomes a unit after passing
to their fraction field. Conversely, clear the denominators of an ideal
membership over that field. A monic relation descends to a polynomial
whose leading coefficient is precisely the nonzero common denominator.
-/

open MvPolynomial
noncomputable section
namespace RationalAbcReading.Elimination

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

-- Project 11 · P.M90908 · lines 9–10
abbrev ComplementField (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

-- Project 11 · P.M90908 · lines 12–14
def localizeComplement : MvPolynomial σ K →ₐ[K] MvPolynomial φ (ComplementField f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

-- Project 11 · P.M90908 · lines 16–19
theorem localizeComplement_variable (v : φ) : localizeComplement f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [localizeComplement, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

-- Project 11 · P.M90908 · lines 21–23
private theorem localizeComplement_outside {s : σ} (h : s ∉ Set.range f) :
    localizeComplement f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [localizeComplement, aeval_X, dite_eq_right h]

-- Project 11 · P.M90908 · lines 25–29
private theorem algebraMap_complement_constant (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementField f K) (C r) =
      algebraMap K (ComplementField f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementField f K),
    MvPolynomial.algebraMap_eq]

-- Project 11 · P.M90908 · lines 31–33
private def splitVariables :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

-- Project 11 · P.M90908 · lines 35–37
private def recombineVariables :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

-- Project 11 · P.M90908 · lines 39–50
private theorem recombine_split (p : MvPolynomial σ K) : recombineVariables f (splitVariables f p) = p := by
  have key : (recombineVariables f).comp (splitVariables f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [splitVariables, recombineVariables, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          splitVariables, aeval_X, dite_eq_left h, recombineVariables, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [splitVariables, aeval_X, dite_eq_right h, recombineVariables]
  exact DFunLike.congr_fun key p

-- Project 11 · P.M90908 · lines 52–63
private theorem localizeComplement_eq_map (p : MvPolynomial σ K) :
    localizeComplement f p = MvPolynomial.map (algebraMap _ (ComplementField f K)) (splitVariables f p) := by
  have key : (localizeComplement f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (ComplementField f K))).comp (splitVariables f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, algebraMap_complement_constant]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [localizeComplement, splitVariables, aeval_X, dite_eq_left h]
      · simp [localizeComplement, splitVariables, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

-- Project 11 · P.M90908 · lines 65–70
theorem localizeComplement_injective : Function.Injective (localizeComplement f (K := K)) := by
  intro p q h
  rw [localizeComplement_eq_map, localizeComplement_eq_map] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementField f K)) h
  rw [← recombine_split f p, ← recombine_split f q, h']

-- Project 11 · P.M90908 · lines 72–77
private theorem localizeComplement_rename (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    localizeComplement f (rename Subtype.val q) = C (algebraMap _ (ComplementField f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [localizeComplement, MvPolynomial.algebraMap_eq, algebraMap_complement_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, localizeComplement_outside f s.2]

-- Project 11 · P.M90908 · lines 79–91
theorem localized_witness_unit {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (localizeComplement f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementField f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementField f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [localizeComplement_rename f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

-- Project 11 · P.M90908 · lines 93–95
def localizedShift (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (ComplementField f K) →ₐ[ComplementField f K] MvPolynomial φ (MvPolynomial φ (ComplementField f K)) :=
  aeval fun v => MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ (X (f v)))

-- Project 11 · P.M90908 · lines 97–113
theorem localizedShift_commutes (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    localizedShift f τ (localizeComplement f Q) = MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ Q) := by
  have key : (localizedShift f τ).toRingHom.comp (localizeComplement f (K := K)).toRingHom =
      (MvPolynomial.map (localizeComplement f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, localizedShift, localizeComplement]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [localizeComplement_variable, localizedShift]
      · simp [localizeComplement_outside f h, localizedShift, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

-- Project 11 · P.M90908 · lines 115–116
def localizeCoefficients : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (ComplementField f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (localizeComplement f (K := K)).toRingHom)

-- Project 11 · P.M90908 · lines 118–133
private theorem clear_polynomial_denominators {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

-- Project 11 · P.M90908 · lines 135–148
private theorem clear_mv_denominators {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

-- Project 11 · P.M90908 · lines 150–170
private theorem clear_ideal_denominators {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

-- Project 11 · P.M90908 · lines 172–173
private abbrev complementDenominators (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

-- Project 11 · P.M90908 · lines 175–193
private theorem common_denominator (y : MvPolynomial φ (ComplementField f K)) :
    ∃ d ∈ complementDenominators f K, ∃ x, (localizeComplement f (K := K)).toRingHom x = (localizeComplement f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [localizeComplement_rename, localizeComplement_rename, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, localizeComplement_variable, mul_assoc]⟩

-- P.M90908:200–232. Clear the ideal membership first and take the
-- constant coefficient in the outer variables. The resulting polynomial
-- has leading coefficient equal to the denominator by monicity.
private theorem clear_monic_ideal_relation {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (g : A →+* B) (hg : Function.Injective g) (D : Submonoid A)
    (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b)
    (G : Set (MvPolynomial φ (Polynomial A))) (p : Polynomial B) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial B)) ∈
      Ideal.span (MvPolynomial.map (Polynomial.mapRingHom g) '' G)) :
    ∃ M : Polynomial A, M.leadingCoeff ∈ D ∧ (C M : MvPolynomial φ (Polynomial A)) ∈ Ideal.span G := by
  have hmv := clear_mv_denominators (ι := φ) (Polynomial.mapRingHom g)
    (D.map Polynomial.C) (clear_polynomial_denominators g D h)
  obtain ⟨d, hd, x, hx, e⟩ := clear_ideal_denominators
    (MvPolynomial.map (Polynomial.mapRingHom g)) _ hmv G (y := C p) hmem
  obtain ⟨d₁, ⟨d₀, hd₀, rfl⟩, rfl⟩ := hd
  rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_mul] at e
  set M := x.coeff 0
  have hcleared : M.map g = Polynomial.C (g d₀) * p := by
    have h0 := congrArg (fun y : MvPolynomial φ (Polynomial B) => y.coeff 0) e
    simpa [M, MvPolynomial.coeff_map] using h0
  have hconstant : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom g) (Polynomial.map_injective _ hg)
    rw [e, MvPolynomial.map_C, Polynomial.coe_mapRingHom, hcleared]
  have hlc : M.leadingCoeff = d₀ := by
    apply hg
    have h1 := Polynomial.leadingCoeff_map_of_injective hg M
    rw [hcleared, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  exact ⟨M, hlc.symm ▸ hd₀, hconstant ▸ hx⟩

set_option maxHeartbeats 1600000 in
-- Project 11 · P.M90908 · lines 195–237
theorem descend_monic_relation (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (ComplementField f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (ComplementField f K)))) ∈ Ideal.span (localizeCoefficients f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨M, ⟨q, hq, hqM⟩, hM⟩ := clear_monic_ideal_relation
    (localizeComplement f (K := K)).toRingHom (localizeComplement_injective f)
    (complementDenominators f K) (common_denominator f) G p hp hmem
  refine ⟨M, ?_, ?_, hM⟩
  · rw [← hqM]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [← hqM, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end RationalAbcReading.Elimination
