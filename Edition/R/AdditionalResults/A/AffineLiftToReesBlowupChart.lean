/- Reading edition
Constructs a lift to a specified blowup chart by evaluating Rees polynomials at the
inverse of a nonzerodivisor generating the extended ideal.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def evalAtInvSelf (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem eval_at_inv_self_monomial (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    evalAtInvSelf φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [evalAtInvSelf]

theorem exists_mul_pow_of_mem_ideal_pow (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem algebra_map_mul_inv_self {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem exists_rees_eval_preimage (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = evalAtInvSelf φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    exists_mul_pow_of_mem_ideal_pow I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have hESpec3 : evalAtInvSelf φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, hESpec3, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    algebra_map_mul_inv_self s, one_pow, mul_one]

def reesEval (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (exists_rees_eval_preimage I φ s hI p).choose

theorem algebra_map_rees_eval (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (reesEval I φ s hI hs p) =
      evalAtInvSelf φ s (p : Polynomial R) :=
  (exists_rees_eval_preimage I φ s hI p).choose_spec

private theorem rees_eval_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesEval I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [algebra_map_rees_eval I φ s hI hs 1]
  simp

private theorem rees_eval_mul (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesEval I φ s hI hs (p * q) = reesEval I φ s hI hs p * reesEval I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, algebra_map_rees_eval, algebra_map_rees_eval, algebra_map_rees_eval, hcoe, map_mul]

private theorem rees_eval_zero (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesEval I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [algebra_map_rees_eval I φ s hI hs 0]
  simp

private theorem rees_eval_add (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesEval I φ s hI hs (p + q) = reesEval I φ s hI hs p + reesEval I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, algebra_map_rees_eval, algebra_map_rees_eval, algebra_map_rees_eval, hcoe, map_add]

def reesEvalHom (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := reesEval I φ s hI hs
  map_one' := rees_eval_one I φ s hI hs
  map_mul' := rees_eval_mul I φ s hI hs
  map_zero' := rees_eval_zero I φ s hI hs
  map_add' := rees_eval_add I φ s hI hs

theorem rees_eval_hom_apply (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    reesEvalHom I φ s hI hs p = reesEval I φ s hI hs p := rfl

theorem rees_eval_hom_algebra_map (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    reesEvalHom I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [rees_eval_hom_apply, algebra_map_rees_eval I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [evalAtInvSelf]

theorem rees_eval_degree_one_eq_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    reesEvalHom I φ s hI hs (reesDegreeOne I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [rees_eval_hom_apply, algebra_map_rees_eval I φ s hI hs, map_one, coe_rees_degree_one,
    eval_at_inv_self_monomial, hbs, pow_one]
  exact algebra_map_mul_inv_self s

theorem rees_eval_generator_eq_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    reesEvalHom I φ s hI hs (reesGenerator I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [rees_eval_hom_apply, algebra_map_rees_eval I φ s hI hs, coe_rees_generator, eval_at_inv_self_monomial, ha,
    pow_one, algebra_map_mul_inv_self,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def specPullbackHom {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem spec_pullback_hom_eq {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    specPullbackHom g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def homogeneousAwayToAway {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (reesComponent J) (reesGenerator J a) →+*
      Localization.Away (reesGenerator J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem homogeneous_away_to_away_apply {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (reesComponent J) (reesGenerator J a)) :
    homogeneousAwayToAway J a p = HomogeneousLocalization.val p := rfl

private theorem rees_eval_generator_powers_is_unit {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (reesGenerator J a),
      IsUnit (reesEvalHom J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = reesGenerator J a ^ n := hn.symm
  rw [hy, map_pow, rees_eval_generator_eq_one J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def chartLift3 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (reesComponent J) (reesGenerator J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (reesGenerator J a))
      (g := reesEvalHom J φ (φ (a : B)) hgen hnzd) (rees_eval_generator_powers_is_unit J φ a hgen hnzd))
    (homogeneousAwayToAway J a)

private theorem chart_to_polynomial_base_map {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    chartLift3 J φ a hgen hnzd (polynomialMap J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((reesDegreeZeroEquiv J r : ↥(reesComponent J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [coe_rees_degree_zero_equiv, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (reesComponent J)
          (Submonoid.powers (reesGenerator J a)) (reesDegreeZeroEquiv J r))
      = Localization.mk ((reesDegreeZeroEquiv J r : ↥(reesComponent J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have hVal2 : HomogeneousLocalization.val (polynomialMap J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (reesGenerator J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [chart_ring_map_apply, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold chartLift3
  rw [RingHom.comp_apply, homogeneous_away_to_away_apply, hVal2, IsLocalization.lift_eq,
    rees_eval_hom_algebra_map]

theorem exists_affine_lift_to_blowup_chart (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (specPullbackHom g) I = Ideal.span {specPullbackHom g (a : R)})
    (hnzd : specPullbackHom g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ blowup I,
      h ≫ ReesBlowup.structureMap3 I = g ∧
        Set.range h.base ⊆ Set.range (chartInclusion I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (chartLift3 I (specPullbackHom g) a hgen hnzd)) ≫
        chartInclusion I a, ?_, ?_⟩
  · have h2 : chartInclusion I a ≫ ReesBlowup.structureMap3 I
        = Spec.map (CommRingCat.ofHom (polynomialMap I a)) := by
      rw [chart_inclusion_comp_structure_map, algebra_map_eq_chart_ring_map]
    have h3 : CommRingCat.ofHom (polynomialMap I a) ≫
          CommRingCat.ofHom (chartLift3 I (specPullbackHom g) a hgen hnzd)
        = CommRingCat.ofHom (specPullbackHom g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => chart_to_polynomial_base_map I (specPullbackHom g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have degree_blockSum_ge : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, spec_pullback_hom_eq,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, degree_blockSum_ge,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (chartLift3 I (specPullbackHom g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end SchemeGeometry
