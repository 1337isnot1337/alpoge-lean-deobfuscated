/- Reading edition
Uses generic points and polynomial calculations on blowup charts to show that dividing out
the exact center order leaves no exceptional component in the transformed ideal’s support.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.E.ExceptionalChartPolynomialEquivalence
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem closure_maximal_irreducible_eq {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem is_closed_maximal_irreducible {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem exists_generic_point_of_maximal {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have hClosedC : IsClosed C := is_closed_maximal_irreducible hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC hClosedC
  exact ⟨ξ, hξ⟩

theorem eq_generic_point_of_specialization {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (hCSub3 : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ genericPoint5 : X} (hξ : closure ({ξ} : Set X) = C) (hCombinedMem3 : genericPoint5 ∈ S)
    (hspec : ξ ∈ closure ({genericPoint5} : Set X)) : genericPoint5 = ξ := by
  have hirr : IsIrreducible (closure ({genericPoint5} : Set X)) :=
    (isIrreducible_singleton (x := genericPoint5)).closure
  have hsub : closure ({genericPoint5} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hCombinedMem3)
  have hCSubset : C ⊆ closure ({genericPoint5} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({genericPoint5} : Set X) = C := hmax _ hirr hsub hCSubset
  have hClosureEq : closure ({genericPoint5} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr hClosureEq).eq

def totalDegree4 {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem total_degree_zero {T : Type*} : totalDegree4 (0 : T →₀ ℕ) = 0 := by
  simp [totalDegree4]

theorem total_degree_add {T : Type*} (f g : T →₀ ℕ) : totalDegree4 (f + g) = totalDegree4 f + totalDegree4 g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem total_degree_single {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    totalDegree4 (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def monomialValue4 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem monomial_value_zero {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    monomialValue4 x (0 : T →₀ ℕ) = 1 := by
  simp [monomialValue4]

theorem monomial_value_add {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    monomialValue4 x (f + g) = monomialValue4 x f * monomialValue4 x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem monomial_value_single {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : monomialValue4 x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem map_monomial_value {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (monomialValue4 x f) = monomialValue4 (fun t => φ (x t)) f := by
  classical
  simp [monomialValue4, Finsupp.prod, map_prod, map_pow]

private theorem prod_pow_mem_ideal_pow_sum {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem monomial_value_mem_ideal_pow {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : monomialValue4 x f ∈ I ^ totalDegree4 f := by
  have h1 : monomialValue4 x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : totalDegree4 f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact prod_pow_mem_ideal_pow_sum x I hx (fun t => f t) f.support

def homogenizedMonomial2 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - totalDegree4 f) * monomialValue4 (fun t : ↥(S.erase s) => x t.1) f

private theorem map_monomial_value_common_factor {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (monomialValue4 u f) = monomialValue4 v f * b ^ totalDegree4 f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [monomial_value_zero, total_degree_zero, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [monomial_value_add, total_degree_add, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [monomial_value_single, total_degree_single, map_pow, h, mul_pow]

theorem map_homogenized_monomial {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (hPhiS : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : totalDegree4 f ≤ c) :
    φ (homogenizedMonomial2 x S s c f) =
      y s ^ c * monomialValue4 (fun t : ↥(S.erase s) => y t.1) f := by
  have hImageEq24 : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨hSomeEq3, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS hSomeEq3
  have hStepEval : homogenizedMonomial2 x S s c f
      = x s ^ (c - totalDegree4 f) * monomialValue4 (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := map_monomial_value_common_factor φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) hImageEq24 f
  rw [hStepEval, map_mul, map_pow, hPhiS, key]
  have hc : y s ^ c = y s ^ (c - totalDegree4 f) * y s ^ totalDegree4 f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def homogenizedMonomialIdeal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, totalDegree4 f ≤ c ∧ a = homogenizedMonomial2 x S s c f}

private theorem homogenized_ideal_eq_span {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    homogenizedMonomialIdeal x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, totalDegree4 f ≤ c ∧
        a = homogenizedMonomial2 x S s c f} := rfl

private theorem homogenized_monomial_mem {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : totalDegree4 f ≤ c) :
    homogenizedMonomial2 x S s c f ∈ homogenizedMonomialIdeal x S s c := by
  rw [homogenized_ideal_eq_span x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem homogenized_mul_pivot_mem_succ {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : totalDegree4 f ≤ c) :
    homogenizedMonomial2 x S s c f * x s ∈ homogenizedMonomialIdeal x S s (c + 1) := by
  have h1 : c + 1 - totalDegree4 f = (c - totalDegree4 f) + 1 := by omega
  have h2 : homogenizedMonomial2 x S s c f * x s = homogenizedMonomial2 x S s (c + 1) f := by
    simp only [homogenizedMonomial2, h1, pow_succ]
    ring
  rw [h2]
  exact homogenized_monomial_mem x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem homogenized_mul_other_mem_succ {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : totalDegree4 f ≤ c)
    (t : ↥(S.erase s)) :
    homogenizedMonomial2 x S s c f * x t.1 ∈ homogenizedMonomialIdeal x S s (c + 1) := by
  have hDegreeAddSingle : totalDegree4 (f + Finsupp.single t 1) = totalDegree4 f + 1 := by
    rw [total_degree_add, total_degree_single]
  have h3 : c + 1 - (totalDegree4 f + 1) = c - totalDegree4 f := by omega
  have h2 : homogenizedMonomial2 x S s c f * x t.1
      = homogenizedMonomial2 x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [homogenizedMonomial2, hDegreeAddSingle, h3, monomial_value_add, monomial_value_single, pow_one]
    ring
  rw [h2]
  refine homogenized_monomial_mem x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [hDegreeAddSingle]
  omega

private theorem mul_coordinate_mem_homogenized_succ {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ homogenizedMonomialIdeal x S s c) :
    r * x i ∈ homogenizedMonomialIdeal x S s (c + 1) := by
  have key : homogenizedMonomialIdeal x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (homogenizedMonomialIdeal x S s (c + 1)) := by
    rw [homogenized_ideal_eq_span x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : homogenizedMonomial2 x S s c f * x i = homogenizedMonomial2 x S s c f * x s := by rw [his]
      rw [hx]
      exact homogenized_mul_pivot_mem_succ x S s c f hf
    · exact homogenized_mul_other_mem_succ x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem mul_span_mem_homogenized_succ {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ homogenizedMonomialIdeal x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ homogenizedMonomialIdeal x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (homogenizedMonomialIdeal x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact mul_coordinate_mem_homogenized_succ x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem span_pow_le_homogenized_ideal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ homogenizedMonomialIdeal x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = homogenizedMonomial2 x S s 0 0 := by
        simp [homogenizedMonomial2, total_degree_zero, monomial_value_zero]
      rw [h0]
      exact homogenized_monomial_mem x S s 0 0 total_degree_zero.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact mul_span_mem_homogenized_succ x S s c r (ih hr) y hy

private theorem map_C_eq_ker_map_quotient {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem is_prime_map_C {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have hDomain : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [map_C_eq_ker_map_quotient P σ]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro hmem
    have h1 : (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) 1 = 0 := RingHom.mem_ker.mp hmem
    rw [map_one] at h1
    have h2 := congrArg (fun f : MvPolynomial σ (R ⧸ P) => MvPolynomial.constantCoeff f) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · intro x y hxy
    rw [RingHom.mem_ker, map_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (RingHom.mem_ker.mpr h)
    · exact Or.inr (RingHom.mem_ker.mpr h)

private theorem coeff_constant_mem_minimal_prime {R : Type*} [CommRing R] {σ : Type*}
    (minPrime : Ideal (MvPolynomial σ R)) [minPrime.IsPrime]
    (hBoundaryCard : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ minPrime → minPrime ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ minPrime) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ minPrime := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) minPrime).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) minPrime
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) minPrime) ≤ minPrime :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have hPrimeComap := hBoundaryCard _
    (is_prime_map_C (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) minPrime) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (hPrimeComap hp)) d)

private theorem C_mul_monomial_value_eq_monomial {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * monomialValue4 (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem le_comap_prime_pow_succ_of_chart {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (hPhiS : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (hYsMem : y s ∈ P)
    (hMinimal22 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (hIndexJ : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (hIdealLeP : J' ≤ P)
    (hStepEq13 : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, hPsiSurj, hΨ⟩ :
      ∃ Ψ : B →+* MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))),
        Function.Surjective Ψ ∧
          ∀ b : B, Ψ b = e (Ideal.Quotient.mk (Ideal.span {y s}) b) := by
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {y s})), ?_, ?_⟩
    · intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨b, ?_⟩
      show e (Ideal.Quotient.mk (Ideal.span {y s}) b) = q
      rw [hb, hz]
    · intro b
      simp
  have hPsiY : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have hPsiPhi : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have hPsiCoord : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have hImageEq24 : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext hPsiCoord
  have hKerLe : RingHom.ker Ψ ≤ P := by
    intro b hb
    have hPsiB : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at hPsiB
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [hPsiB, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hYsMem)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have hComapMapLe : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, hp0Mem, hpMapEq⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ hPsiSurj).mp (Ideal.mem_comap.mp hb)
    have hSubKer : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, hpMapEq, sub_self]
    have hSumMem : (b - p0) + p0 ∈ P := P.add_mem (hKerLe hSubKer) hp0Mem
    simpa using hSumMem
  have hPprime : (Ideal.map Ψ P).IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
          ∈ Ideal.map Ψ P := by
        rw [htop]
        exact Submodule.mem_top
      have h2 : (1 : B) ∈ Ideal.comap Ψ (Ideal.map Ψ P) := by
        rw [Ideal.mem_comap, map_one]
        exact h1
      have hTop : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact hComapMapLe h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› hTop
    · intro p q hpq
      obtain ⟨b, rfl⟩ := hPsiSurj p
      obtain ⟨b', rfl⟩ := hPsiSurj q
      have hb : b * b' ∈ P := by
        apply hComapMapLe
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have hBoundaryCard : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) hComapMapLe
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, hPsiY]
      exact K.zero_mem
    have h4 := hMinimal22 (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, hPhiS]
      exact hYsMem
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ hYsMem
  have hMonomialMem : ∀ f : ↥(S.erase s) →₀ ℕ, totalDegree4 f ≤ c →
      homogenizedMonomial2 x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - totalDegree4 f) ∈ Ideal.comap φ P ^ (c - totalDegree4 f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : monomialValue4 (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ totalDegree4 f :=
      monomial_value_mem_ideal_pow (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ homogenizedMonomialIdeal x S s c :=
    span_pow_le_homogenized_ideal x S s hs c (hIndexJ ha)
  have haSpan : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, totalDegree4 f ≤ c ∧ b = homogenizedMonomial2 x S s c f} := haM
  obtain ⟨cf, hcfSupport, hcfSum⟩ := Submodule.mem_span_set.mp haSpan
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      totalDegree4 f ≤ c ∧ g = homogenizedMonomial2 x S s c f := by
    intro g hg
    exact hcfSupport (Finset.mem_coe.mpr hg)
  choose! exponents hfDegree hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, exponents g = exponents g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← hcfSum]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * homogenizedMonomial2 x S s c (exponents i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * monomialValue4 (fun t : ↥(S.erase s) => y t.1) (exponents i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, map_homogenized_monomial φ x y S s hPhiS hφ c (exponents i) (hfDegree i hi)]
    ring
  have hImageMemMul : φ a ∈ Ideal.span {y s ^ c} * J' := hStepEq13 (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, hjMem, hProdEq⟩ := Ideal.mem_span_singleton_mul.mp hImageMemMul
  have hSumEqJ : (∑ i ∈ cf.support, φ (cf i) *
      monomialValue4 (fun t : ↥(S.erase s) => y t.1) (exponents i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact hProdEq.symm
  have hSumMemP : (∑ i ∈ cf.support, φ (cf i) *
      monomialValue4 (fun t : ↥(S.erase s) => y t.1) (exponents i)) ∈ P := by
    rw [hSumEqJ]
    exact hIdealLeP hjMem
  have hPsiSum : Ψ (∑ i ∈ cf.support, φ (cf i) *
        monomialValue4 (fun t : ↥(S.erase s) => y t.1) (exponents i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (exponents i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, hPsiPhi, map_monomial_value, hImageEq24]
    exact C_mul_monomial_value_eq_monomial (exponents i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (exponents i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (exponents g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have hOtherCoeff : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (exponents g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (exponents g₀) = 0 := by
      intro g hg hNe
      have hne' : exponents g ≠ exponents g₀ := fun hh => hNe (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ hOtherCoeff,
      MvPolynomial.coeff_monomial]
    simp
  have hCoeffMemComap : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        monomialValue4 (fun t : ↥(S.erase s) => y t.1) (exponents i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ hSumMemP
    rw [hPsiSum] at h1
    have h2 := coeff_constant_mem_minimal_prime (Ideal.map Ψ P) hBoundaryCard h1 (exponents g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [hPsiPhi]
      exact h2
    exact Ideal.mem_comap.mpr (hComapMapLe (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (hCoeffMemComap i hi) (hMonomialMem (exponents i) (hfDegree i hi))

private theorem map_germ_prime_le_maximal_ideal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem mem_support_iff_ideal_le_prime_ideal {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact ideal_le_prime_of_mem_support I hU x.2 hx
  · intro hx
    rw [mem_support_iff_stalk_le_maximal, stalk_ideal_eq_germ_map I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (map_germ_prime_le_maximal_ideal hU x)

private theorem le_order_at_of_le_affine_prime_pow {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ orderAt J (x : X) := by
  rw [le_order_at_iff_stalk_le_pow, stalk_ideal_eq_germ_map J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (map_germ_prime_le_maximal_ideal hU x) n

private theorem exists_point_of_affine_prime {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem exceptional_component_not_in_support {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : CenterHasNormalCrossings p Z E)
    (π : X₁ ⟶ X) (hπ : isBlowup π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (hSplit23 : ∀ x : X, x ∈ Z.support → orderAt J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (hFactor41 : exceptionalIdeal π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (hIrred14 : IsIrreducible C)
    (hCSubset : C ⊆ ((exceptionalIdeal π Z).support : Set X₁))
    (hMaximal15 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((exceptionalIdeal π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro hSupportSub
  have hSmoothZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_center_normal_crossings Z E hE
  have hclosed : IsClosed ((exceptionalIdeal π Z).support : Set X₁) :=
    (exceptionalIdeal π Z).support.2
  obtain ⟨ξ, hξ⟩ := exists_generic_point_of_maximal hIrred14 hCSubset hMaximal15 hclosed
  have hXiMemC : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have hXiMemExc : ξ ∈ (exceptionalIdeal π Z).support := hCSubset hXiMemC
  have hXiMemJ : ξ ∈ J'.support := hSupportSub hXiMemC
  have hPointSupport : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← exceptional_ideal_eq_comap π Z]; exact hXiMemExc
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, hzMem, hSpan⟩ :=
    exists_chart_spanning_smooth_ideal p Z (π.base ξ) hPointSupport
  have hZU : restrictIdeal2 Z U = cc.coordinateIdeal S :=
    restrict_ideal_eq_of_span_coordinates hU cc Z S hSpan
  have hXiDomain2 : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := hzMem
  obtain ⟨s, hs, hyMem⟩ := exists_mem_coordinate_blowup_chart π cc S hπ hZU ξ hXiDomain2
  set B := coordinateBlowupChart π cc S hπ hZU s hs with hBDef
  have hV : IsAffineOpen B.domain := coordinate_blowup_chart_affine hU hπ hZU hs
  set φ := (π.appLE U B.domain B.domainLePreimage).hom with hPhiEq4
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, hyMem⟩).asIdeal with hPEq
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, hyMem⟩).isPrime
  have hExceptionalIdeal : (exceptionalIdeal π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.chart2.coord2 s} :=
    exceptional_ideal_eq_span_pivot hU hπ hZU hs
  have hYsMem : B.chart2.coord2 s ∈ P := by
    have h := (mem_support_iff_ideal_le_prime_ideal (exceptionalIdeal π Z) hV ⟨ξ, hyMem⟩).mp hXiMemExc
    rw [hExceptionalIdeal] at h
    exact h (Ideal.mem_span_singleton_self _)
  have hIdealLeP : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (mem_support_iff_ideal_le_prime_ideal J' hV ⟨ξ, hyMem⟩).mp hXiMemJ
  have hPhiS : φ (cc.coord2 s) = B.chart2.coord2 s := B.appLE_coord_self
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.coord2 i) = B.chart2.coord2 i * B.chart2.coord2 s := by
    intro i hi his
    exact B.appLE_coord_mem_center i hi his
  have hy : B.chart2.coord2 s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    coord_mem_non_zero_divisors hV B.chart2 s
  set e0 := coordinateExceptionalEquiv hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart2.coord2 s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.coord2 '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq hSpan)) with heDef
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coord2 '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      coordinate_exceptional_equiv_pullback hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq hSpan).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coord2 '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk hSpan a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (B.chart2.coord2 t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨hSomeEq3, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (B.chart2.coord2 t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨hSomeEq3, htS⟩⟩ :=
      coordinate_exceptional_equiv_ratio hU hπ hZU hs t.1 htS hSomeEq3
    show MvPolynomial.map (Ideal.quotEquivOfEq hSpan).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}) (B.chart2.coord2 t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have hMinimal22 : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.chart2.coord2 s ∈ Q → P ≤ Q := by
    intro Q hQ hQP hQMem
    have := hQ
    obtain ⟨pt, hPtSpec⟩ := exists_point_of_affine_prime hV ⟨Q, hQ⟩
    have hPtExceptional : (pt : X₁) ∈ (exceptionalIdeal π Z).support := by
      rw [mem_support_iff_ideal_le_prime_ideal (exceptionalIdeal π Z) hV pt, hPtSpec, hExceptionalIdeal]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQMem)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have hQLe : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, hyMem⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, hyMem⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp hQLe
    have hFromSpecXi : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, hyMem⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, hyMem⟩
    have hFromSpecQ : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← hPtSpec]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have hQSpec14 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [hFromSpecQ]
      exact subset_closure rfl
    have hClosureSub := closure_minimal (Set.singleton_subset_iff.mpr hQSpec14) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, hyMem⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := hClosureSub
      rwa [hFromSpecXi] at h3
    have hxx := eq_generic_point_of_specialization hIrred14 hCSubset hMaximal15 hclosed
      hξ hPtExceptional h2
    have hPtEqXi : pt = (⟨ξ, hyMem⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [hPtEqXi] at hPtSpec
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hPtSpec)
  have hSupportLocal : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ orderLocus J c := by
    intro x hx _
    rw [mem_order_locus_iff]
    exact le_of_eq (hSplit23 x hx).symm
  have hIdealLe : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.coord2 '' (S : Set (Fin m))) ^ c := by
    have h := le_coord_pow_of_order_on_affine p hU cc Z S hZU c J hSupportLocal
    rw [hSpan] at h
    exact h
  have hStepEq13 : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.chart2.coord2 s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.domainLePreimage
    have h2 : ((exceptionalIdeal π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((exceptionalIdeal π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((exceptionalIdeal π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((exceptionalIdeal π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← hFactor41, h2, hExceptionalIdeal, ← Ideal.span_singleton_pow]
  have hMemMap := le_comap_prime_pow_succ_of_chart φ cc.coord2 B.chart2.coord2 S s hs hPhiS hφ hy
    e heC heX P hYsMem hMinimal22 c (J.ideal ⟨U, hU⟩) hIdealLe (J'.ideal ⟨B.domain, hV⟩) hIdealLeP hStepEq13
  have hComapPrime : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨newPoint, hNewPointSpec⟩ :=
    exists_point_of_affine_prime hU ⟨Ideal.comap φ P, hComapPrime⟩
  have hNewPointMem : (newPoint : X) ∈ Z.support := by
    rw [mem_support_iff_ideal_le_prime_ideal Z hU newPoint, hNewPointSpec, hSpan]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.coord2 i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [hPhiS]
      exact hYsMem
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ hYsMem
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ orderAt J (newPoint : X) := by
    refine le_order_at_of_le_affine_prime_pow J hU newPoint (c + 1) ?_
    rw [hNewPointSpec]
    exact hMemMap
  rw [hSplit23 _ hNewPointMem] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end SchemeGeometry

end
