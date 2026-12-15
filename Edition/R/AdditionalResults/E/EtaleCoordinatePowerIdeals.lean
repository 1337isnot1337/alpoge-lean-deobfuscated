/- Reading edition
Uses flatness to establish cancellation for étale coordinates, computes intersections of
their power ideals, and proves primality of coordinates after suitable localization.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinateHyperplaneReducedness
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.R.RegularLocalRingsAndParameterProducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

namespace SchemeGeometry

open TensorProduct in
private theorem flat_algebraMap_mul_cancel (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (r : R)
    (hr : Function.Injective fun x : R => r * x) (u v : S)
    (h : algebraMap R S r * u = algebraMap R S r * v) : u = v := by
  have hMulInj : Function.Injective (LinearMap.mulLeft R r) := by
    intro x y hxy
    have hxy' : r * x = r * y := by simpa using hxy
    exact hr hxy'
  have hinj : Function.Injective ((LinearMap.mulLeft R r).rTensor S) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
    exact hMulInj
  have key : ∀ w : S,
      (TensorProduct.lid R S) (((LinearMap.mulLeft R r).rTensor S) ((1 : R) ⊗ₜ[R] w)) = r • w := by
    intro w
    simp [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.lid_tmul]
  have h' : (1 : R) ⊗ₜ[R] u = (1 : R) ⊗ₜ[R] v := by
    apply hinj
    apply (TensorProduct.lid R S).injective
    rw [key u, key v, Algebra.smul_def, Algebra.smul_def]
    exact h
  have h'' : (TensorProduct.lid R S) ((1 : R) ⊗ₜ[R] u)
      = (TensorProduct.lid R S) ((1 : R) ⊗ₜ[R] v) := by
    rw [h']
  simpa using h''

theorem coordinateImage_mul_cancel (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (j : Fin m) (u v : S) (h : coordinateImage k m S j * u = coordinateImage k m S j * v) :
    u = v := by
  have : Module.Flat (affineCoordinateRing k m) S := inferInstance
  rw [coordinate_image_def] at h
  refine flat_algebraMap_mul_cancel (affineCoordinateRing k m) S _ ?_ u v h
  exact mul_right_injective₀ (MvPolynomial.X_ne_zero _)

private theorem mv_eval_aux.{v, w} {σ : Type v} {K : Type w} [Field K]
    (i t : σ) (hNe54 : t ≠ i) (a b : ℕ) (r : MvPolynomial σ K)
    (h : (MvPolynomial.X i : MvPolynomial σ K) ^ a ∣
        (MvPolynomial.X t : MvPolynomial σ K) ^ b * r) :
    (MvPolynomial.X i : MvPolynomial σ K) ^ a ∣ r := by
  have hprime : Prime (MvPolynomial.X i : MvPolynomial σ K) := by
    apply MvPolynomial.X_prime
  have hnd : ¬ ((MvPolynomial.X i : MvPolynomial σ K) ∣
      (MvPolynomial.X t : MvPolynomial σ K) ^ b) :=
    fun hd => hNe54 (MvPolynomial.X_dvd_X.mp (hprime.dvd_of_dvd_pow hd)).symm
  exact hprime.pow_dvd_of_dvd_mul_left a hnd h

open TensorProduct in
private theorem flat_cancel_mod_principal {R : Type u} {S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (u v : R)
    (hR : ∀ r : R, v * r ∈ Ideal.span ({u} : Set R) → r ∈ Ideal.span ({u} : Set R))
    (f : S) (hf : algebraMap R S v * f ∈ Ideal.span ({algebraMap R S u} : Set S)) :
    f ∈ Ideal.span ({algebraMap R S u} : Set S) := by
  classical
  have hSmulMk : ∀ a b : R,
      a • (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) b)
        = Ideal.Quotient.mk (Ideal.span ({u} : Set R)) (a * b) := by
    intro a b
    rw [map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have hLsmulInj : Function.Injective (LinearMap.lsmul R (R ⧸ Ideal.span ({u} : Set R)) v) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.lsmul_apply, hSmulMk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hR p (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  have hTensorInj : Function.Injective
      (LinearMap.lTensor S (LinearMap.lsmul R (R ⧸ Ideal.span ({u} : Set R)) v)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hLsmulInj
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
  have hu0 : (u • (1 : R ⧸ Ideal.span ({u} : Set R))) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({u} : Set R))), hSmulMk, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u)
  have hvf : v • f = u • g := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hg
  have hTensorEq : (f ⊗ₜ[R] (1 : R ⧸ Ideal.span ({u} : Set R)) :
      S ⊗[R] (R ⧸ Ideal.span ({u} : Set R))) = 0 := by
    apply hTensorInj
    rw [map_zero, LinearMap.lTensor_tmul, LinearMap.lsmul_apply, ← TensorProduct.smul_tmul,
      hvf, TensorProduct.smul_tmul, hu0, TensorProduct.tmul_zero]
  have hQ : ∀ a ∈ Ideal.span ({u} : Set R),
      ((Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S))).comp
          (Algebra.ofId R S)) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hfin := congrArg
    (⇑(Algebra.TensorProduct.lift
      (Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S)))
      (Ideal.Quotient.liftₐ (Ideal.span ({u} : Set R))
        ((Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S))).comp
          (Algebra.ofId R S)) hQ)
      (fun _ _ => Commute.all _ _))) hTensorEq
  rw [map_zero, Algebra.TensorProduct.lift_tmul, map_one, mul_one] at hfin
  have hMkZero : Ideal.Quotient.mk (Ideal.span ({algebraMap R S u} : Set S)) f = 0 := hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hMkZero

theorem cancel_distinct_coord_pow_mod_pow (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (j s : Fin m) (hjs : j ≠ s) (a b : ℕ) (f : S)
    (h : coordinateImage k m S s ^ b * f ∈
        Ideal.span ({coordinateImage k m S j ^ a} : Set S)) :
    f ∈ Ideal.span ({coordinateImage k m S j ^ a} : Set S) := by
  classical
  have : Module.Flat (affineCoordinateRing k m) S := inferInstance
  have hR : ∀ r : affineCoordinateRing k m,
      (MvPolynomial.X (ULift.up s) : affineCoordinateRing k m) ^ b * r ∈
          Ideal.span ({(MvPolynomial.X (ULift.up j) : affineCoordinateRing k m) ^ a} :
            Set (affineCoordinateRing k m)) →
        r ∈ Ideal.span ({(MvPolynomial.X (ULift.up j) : affineCoordinateRing k m) ^ a} :
            Set (affineCoordinateRing k m)) := by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr ⊢
    refine mv_eval_aux (ULift.up j) (ULift.up s) ?_ a b r hr
    intro hc
    exact hjs (congrArg ULift.down hc).symm
  have hCoordPow : coordinateImage k m S j ^ a
      = algebraMap (affineCoordinateRing k m) S
        ((MvPolynomial.X (ULift.up j) : affineCoordinateRing k m) ^ a) := by
    rw [coordinate_image_def, map_pow]
  have hseq : coordinateImage k m S s ^ b
      = algebraMap (affineCoordinateRing k m) S
        ((MvPolynomial.X (ULift.up s) : affineCoordinateRing k m) ^ b) := by
    rw [coordinate_image_def, map_pow]
  rw [hCoordPow] at h ⊢
  rw [hseq] at h
  exact flat_cancel_mod_principal _ _ hR f h

private theorem cancel_coord_prod_mod_pow_induction (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S]
    (a : Fin m → ℕ) (j : Fin m) (c : ℕ) :
    ∀ (T : Finset (Fin m)), j ∉ T → ∀ g : S,
      (∏ s ∈ T, coordinateImage k m S s ^ a s) * g ∈
        Ideal.span ({coordinateImage k m S j ^ c} : Set S) →
      g ∈ Ideal.span ({coordinateImage k m S j ^ c} : Set S) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _ g h
      simpa using h
  | insert s T' hs ih =>
      intro hj g h
      have hjs : j ≠ s := by
        rintro rfl
        exact hj (Finset.mem_insert_self _ _)
      have hjNotMem2 : j ∉ T' := fun hmem => hj (Finset.mem_insert_of_mem hmem)
      rw [Finset.prod_insert hs] at h
      have h' : coordinateImage k m S s ^ a s *
          ((∏ t ∈ T', coordinateImage k m S t ^ a t) * g) ∈
          Ideal.span ({coordinateImage k m S j ^ c} : Set S) := by
        rw [← mul_assoc]
        exact h
      have hStep := cancel_distinct_coord_pow_mod_pow k m S j s hjs c (a s) _ h'
      exact ih hjNotMem2 g hStep

theorem cancel_coord_prod_mod_pow (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) (j : Fin m) (hj : j ∉ T) (c : ℕ) (g : S)
    (h : (∏ s ∈ T, coordinateImage k m S s ^ a s) * g ∈
        Ideal.span ({coordinateImage k m S j ^ c} : Set S)) :
    g ∈ Ideal.span ({coordinateImage k m S j ^ c} : Set S) :=
  cancel_coord_prod_mod_pow_induction k m S a j c T hj g h

theorem inf_coord_pow_prod_eq_span_mul (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) (t : Fin m) (ht : t ∉ T) :
    Ideal.span ({coordinateImage k m S t ^ a t} : Set S) ⊓
        Ideal.span ({∏ s ∈ T, coordinateImage k m S s ^ a s} : Set S) =
      Ideal.span
        ({coordinateImage k m S t ^ a t * ∏ s ∈ T, coordinateImage k m S s ^ a s} : Set S) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
    rw [Ideal.mem_span_singleton] at hf2
    obtain ⟨g, rfl⟩ := hf2
    have hg : g ∈ Ideal.span ({coordinateImage k m S t ^ a t} : Set S) :=
      cancel_coord_prod_mod_pow k m S T a t ht (a t) g hf1
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨h, rfl⟩ := hg
    rw [Ideal.mem_span_singleton]
    exact ⟨h, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_inf]
    constructor
    · exact Ideal.mem_span_singleton.2
        ⟨(∏ s ∈ T, coordinateImage k m S s ^ a s), rfl⟩
    · exact Ideal.mem_span_singleton.2
        ⟨coordinateImage k m S t ^ a t, mul_comm _ _⟩

theorem iInf_coord_pow_eq_span_prod (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) :
    (⨅ j ∈ T, Ideal.span ({coordinateImage k m S j ^ a j} : Set S)) =
      Ideal.span ({∏ j ∈ T, coordinateImage k m S j ^ a j} : Set S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T' ht ih =>
      rw [Finset.iInf_insert, ih, Finset.prod_insert ht]
      exact inf_coord_pow_prod_eq_span_mul k m S T' a t ht

theorem localized_coordinate_mul_cancel (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] (j : Fin m) (u v : A)
    (h : algebraMap S A (coordinateImage k m S j) * u
        = algebraMap S A (coordinateImage k m S j) * v) :
    u = v := by
  have hw : algebraMap S A (coordinateImage k m S j) * (u - v) = 0 := by
    rw [mul_sub, h, sub_self]
  have hsurj : ∃ y : S × q.primeCompl,
      (u - v) * algebraMap S A (y.2 : S) = algebraMap S A y.1 := by
    apply IsLocalization.surj
  obtain ⟨y, hy⟩ := hsurj
  have h0 : algebraMap S A (coordinateImage k m S j * y.1) = algebraMap S A 0 := by
    rw [map_mul, ← hy, ← mul_assoc, hw, zero_mul, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl A).mp h0
  have hc' : (c : S) * (coordinateImage k m S j * y.1) = 0 := by
    rw [hc, mul_zero]
  have hca : coordinateImage k m S j * ((c : S) * y.1)
      = coordinateImage k m S j * 0 := by
    linear_combination hc'
  have hcMul : (c : S) * y.1 = 0 :=
    coordinateImage_mul_cancel k m S j _ _ hca
  have ha : algebraMap S A y.1 = 0 := by
    have ha' : algebraMap S A y.1 = algebraMap S A 0 :=
      (IsLocalization.eq_iff_exists q.primeCompl A).mpr ⟨c, by rw [mul_zero, hcMul]⟩
    rw [ha', map_zero]
  have hDiffZero : (u - v) * algebraMap S A (y.2 : S) = 0 := by rw [hy, ha]
  obtain ⟨w, hwu⟩ := IsLocalization.map_units A y.2
  have h2 : ((u - v) * algebraMap S A (y.2 : S)) * (↑w⁻¹ : A) = 0 := by
    rw [hDiffZero, zero_mul]
  rw [← hwu, mul_assoc, Units.mul_inv, mul_one] at h2
  have h3 := congrArg (fun t : A => t + v) h2
  simpa using h3

theorem localized_coordinate_span_isPrime (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : coordinateImage k m S j ∈ q) :
    (Ideal.span ({algebraMap S A (coordinateImage k m S j)} : Set A)).IsPrime := by
  have : IsRegularLocalRing A := regular_local_etale_localization k m S q A
  have hCoordMemQ : ∀ i ∈ ({j} : Finset (Fin m)), coordinateImage k m S i ∈ q := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hj
  have hCoordMemMax : ∀ i ∈ ({j} : Finset (Fin m)),
      algebraMap S A (coordinateImage k m S i) ∈ IsLocalRing.maximalIdeal A := by
    intro i hi
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hCoordMemQ i hi)
  have hli := coordinates_cotangent_lin_indep k m S q A {j} hCoordMemQ hCoordMemMax
  exact IsRegularLocalRing.span_prime_of_cotangent_indep
    (fun i : { x : Fin m // x ∈ ({j} : Finset (Fin m)) } =>
      algebraMap S A (coordinateImage k m S (i : Fin m)))
    (fun i => hCoordMemMax (i : Fin m) i.2) hli ⟨j, Finset.mem_singleton_self j⟩

theorem localized_coordinate_prime (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : coordinateImage k m S j ∈ q) :
    Prime (algebraMap S A (coordinateImage k m S j)) := by
  have hP : (Ideal.span ({algebraMap S A (coordinateImage k m S j)} : Set A)).IsPrime :=
    localized_coordinate_span_isPrime k m S q A j hj
  have hCoordNe : algebraMap S A (coordinateImage k m S j) ≠ 0 := by
    intro h
    have h1 : algebraMap S A (coordinateImage k m S j) * (1 : A)
        = algebraMap S A (coordinateImage k m S j) * (0 : A) := by
      rw [h, zero_mul, zero_mul]
    have h2 : (1 : A) = 0 :=
      localized_coordinate_mul_cancel k m S q A j 1 0 h1
    exact one_ne_zero h2
  refine ⟨hCoordNe, ?_, ?_⟩
  · intro hu
    exact hP.ne_top (Ideal.span_singleton_eq_top.mpr hu)
  · intro a b hab
    have hmem : a * b ∈ Ideal.span ({algebraMap S A (coordinateImage k m S j)} : Set A) :=
      Ideal.mem_span_singleton.mpr hab
    rcases hP.mem_or_mem hmem with h | h
    · exact Or.inl (Ideal.mem_span_singleton.mp h)
    · exact Or.inr (Ideal.mem_span_singleton.mp h)

private theorem prime_pow_dvd_of_dvd_mul {A : Type u} [CommRing A] {x : A}
    (hp : Prime x) (hBoxEq : ∀ u v : A, x * u = x * v → u = v) {s : A} (hs : ¬ x ∣ s) :
    ∀ (c : ℕ) (f : A), x ^ c ∣ s * f → x ^ c ∣ f := by
  intro c
  induction c with
  | zero =>
      intro f _
      rw [pow_zero]
      exact one_dvd f
  | succ n ih =>
      intro f hf
      have hDvd12 : x ∣ s * f := dvd_trans (dvd_pow_self x (Nat.succ_ne_zero n)) hf
      have hxf : x ∣ f := by
        rcases hp.2.2 s f hDvd12 with h | h
        · exact absurd h hs
        · exact h
      obtain ⟨g, rfl⟩ := hxf
      obtain ⟨t, ht⟩ := hf
      have h2 : x * (s * g) = x * (x ^ n * t) := by linear_combination ht
      have h3 : s * g = x ^ n * t := hBoxEq _ _ h2
      obtain ⟨u, hu⟩ := ih g ⟨t, h3⟩
      exact ⟨u, by rw [hu]; ring⟩

theorem localized_coord_pow_cancel (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : coordinateImage k m S j ∈ q) (c : ℕ) (f s : A)
    (hs : s ∉ Ideal.span ({algebraMap S A (coordinateImage k m S j)} : Set A))
    (h : s * f ∈ Ideal.span ({algebraMap S A (coordinateImage k m S j) ^ c} : Set A)) :
    f ∈ Ideal.span ({algebraMap S A (coordinateImage k m S j) ^ c} : Set A) := by
  have hprime : Prime (algebraMap S A (coordinateImage k m S j)) :=
    localized_coordinate_prime k m S q A j hj
  have hBoxEq : ∀ u v : A,
      algebraMap S A (coordinateImage k m S j) * u
        = algebraMap S A (coordinateImage k m S j) * v → u = v :=
    fun u v huv => localized_coordinate_mul_cancel k m S q A j u v huv
  have hs' : ¬ algebraMap S A (coordinateImage k m S j) ∣ s := by
    intro hd
    exact hs (Ideal.mem_span_singleton.2 hd)
  rw [Ideal.mem_span_singleton] at h ⊢
  exact prime_pow_dvd_of_dvd_mul hprime hBoxEq hs' c f h

theorem localized_coord_prod_span_filter (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime]
    (A : Type u) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    [DecidablePred fun j : Fin m => coordinateImage k m S j ∈ q]
    (T : Finset (Fin m)) (a : Fin m → ℕ) :
    Ideal.span
        ({algebraMap S A (∏ j ∈ T, coordinateImage k m S j ^ a j)} : Set A) =
      Ideal.span
        ({algebraMap S A
            (∏ j ∈ T.filter (fun j => coordinateImage k m S j ∈ q),
              coordinateImage k m S j ^ a j)} : Set A) := by
  have hsplit : (∏ j ∈ T, coordinateImage k m S j ^ a j)
      = (∏ j ∈ T.filter (fun j => coordinateImage k m S j ∈ q),
          coordinateImage k m S j ^ a j)
        * (∏ j ∈ T.filter (fun j => ¬ (coordinateImage k m S j ∈ q)),
          coordinateImage k m S j ^ a j) :=
    (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  have hunit : IsUnit (algebraMap S A
      (∏ j ∈ T.filter (fun j => ¬ (coordinateImage k m S j ∈ q)),
        coordinateImage k m S j ^ a j)) := by
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun x y hx hy => hx.mul hy) isUnit_one ?_
    intro j hj
    rw [Finset.mem_filter] at hj
    have hu : IsUnit (algebraMap S A (coordinateImage k m S j)) :=
      IsLocalization.map_units A (⟨coordinateImage k m S j, hj.2⟩ : q.primeCompl)
    rw [map_pow]
    exact hu.pow _
  rw [hsplit, map_mul]
  exact Ideal.span_singleton_mul_right_unit hunit _

end SchemeGeometry
