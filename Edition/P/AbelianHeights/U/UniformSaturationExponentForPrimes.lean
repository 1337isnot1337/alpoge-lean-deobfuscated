/- Reading edition
Proves that saturating an integer polynomial ideal by Δ needs only a power of Δ that is
uniform over all fields of sufficiently large characteristic, using Noetherian
stabilization, coefficientwise linear functionals and reduction mod p.
-/

module
public import P.AbelianHeights.E.EffectiveSaturationAndIdealMembership
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic

noncomputable section

public section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem colon_chain_stabilizes {A : Type*} [CommRing A] [IsNoetherianRing A] (L : Ideal A)
    (c : ℕ → A) (hc : ∀ n m, n ≤ m → c n ∣ c m) :
    ∃ N, ∀ n, N ≤ n → ∀ a, c n * a ∈ L → c N * a ∈ L := by
  let f : ℕ →o Ideal A :=
    ⟨fun n => Submodule.comap (LinearMap.mulLeft A (c n)) L, fun n m h => by
      intro a ha
      obtain ⟨d, hd⟩ := hc n m h
      simp only [Submodule.mem_comap, LinearMap.mulLeft_apply] at ha ⊢
      rw [hd, mul_comm (c n) d, mul_assoc]
      exact L.mul_mem_left d ha⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).mpr inferInstance f
  refine ⟨N, fun n hn a ha => ?_⟩
  have h1 : a ∈ f n := ha
  rw [← hN n hn] at h1
  exact h1

private theorem exists_mul_of_map_zmod_eq_zero {ι : Type*} (p : ℕ) (g : MvPolynomial ι ℤ)
    (hg : map (Int.castRingHom (ZMod p)) g = 0) : ∃ h, g = (p : MvPolynomial ι ℤ) * h := by
  classical
  have hdvd : ∀ m, (p : ℤ) ∣ g.coeff m := fun m => by
    have h1 : (map (Int.castRingHom (ZMod p)) g).coeff m =
        (0 : MvPolynomial ι (ZMod p)).coeff m := by
      rw [hg]
    rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  refine ⟨∑ m ∈ g.support, monomial m (g.coeff m / p), ?_⟩
  conv_lhs => rw [g.as_sum]
  rw [show (p : MvPolynomial ι ℤ) = C (p : ℤ) from (map_natCast C p).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

private def applyFunctionalToCoeffs {ι F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (φ : K →ₗ[F] F) (f : MvPolynomial ι K) : MvPolynomial ι F :=
  ∑ m ∈ f.support, monomial m (φ (f.coeff m))

section HeightBounds14

variable {ι F K : Type*} [CommRing F] [CommRing K] [Algebra F K] (φ : K →ₗ[F] F)

private theorem coeff_applyFunctionalToCoeffs (f : MvPolynomial ι K) (n : ι →₀ ℕ) :
    (applyFunctionalToCoeffs φ f).coeff n = φ (f.coeff n) := by
  classical
  unfold applyFunctionalToCoeffs
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem applyFunctionalToCoeffs_add (f g : MvPolynomial ι K) :
    applyFunctionalToCoeffs φ (f + g) = applyFunctionalToCoeffs φ f + applyFunctionalToCoeffs φ g := by
  ext n
  simp [coeff_applyFunctionalToCoeffs]

private theorem applyFunctionalToCoeffs_zero : applyFunctionalToCoeffs φ (0 : MvPolynomial ι K) = 0 := by
  ext n
  simp [coeff_applyFunctionalToCoeffs]

private theorem applyFunctionalToCoeffs_int_mul (g : MvPolynomial ι ℤ) (h : MvPolynomial ι K) :
    applyFunctionalToCoeffs φ (map (Int.castRingHom K) g * h) = map (Int.castRingHom F) g * applyFunctionalToCoeffs φ h := by
  classical
  ext n
  rw [coeff_applyFunctionalToCoeffs, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_map, coeff_applyFunctionalToCoeffs, eq_intCast, eq_intCast,
    ← map_intCast (algebraMap F K), ← Algebra.smul_def, φ.map_smul, smul_eq_mul]

private theorem applyFunctionalToCoeffs_mem_map (J : Ideal (MvPolynomial ι ℤ)) {x : MvPolynomial ι K}
    (hx : x ∈ J.map (map (Int.castRingHom K))) :
    applyFunctionalToCoeffs φ x ∈ J.map (map (Int.castRingHom F)) := by
  suffices h : ∀ c, applyFunctionalToCoeffs φ (c * x) ∈ J.map (map (Int.castRingHom F)) by
    simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    intro c
    rw [mul_comm, applyFunctionalToCoeffs_int_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hj)
  | zero =>
    intro c
    rw [mul_zero, applyFunctionalToCoeffs_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    intro c
    rw [mul_add, applyFunctionalToCoeffs_add]
    exact add_mem (hy c) (hz c)
  | smul d y _ hy =>
    intro c
    rw [smul_eq_mul, ← mul_assoc]
    exact hy (c * d)

end HeightBounds14

private theorem mem_map_of_forall_functional {ι F K : Type*} [Field F] [Field K] [Algebra F K]
    (J : Ideal (MvPolynomial ι ℤ)) (f : MvPolynomial ι K)
    (hf : ∀ φ : K →ₗ[F] F, applyFunctionalToCoeffs φ f ∈ J.map (map (Int.castRingHom F))) :
    f ∈ J.map (map (Int.castRingHom K)) := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  let S := f.support.biUnion fun m => (b.repr (f.coeff m)).support
  have hsum : f = ∑ i ∈ S, C (b i) * map (algebraMap F K) (applyFunctionalToCoeffs (b.coord i) f) := by
    ext n
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hsub : (b.repr (f.coeff n)).support ⊆ S := by
      intro i hi
      by_cases hn : n ∈ f.support
      · exact Finset.mem_biUnion.mpr ⟨n, hn, hi⟩
      · rw [notMem_support_iff.mp hn, map_zero] at hi
        simp at hi
    rw [← Finset.sum_subset hsub fun i _ hi => by
      rw [coeff_applyFunctionalToCoeffs, Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hi, map_zero,
        mul_zero]]
    conv_lhs => rw [← b.linearCombination_repr (f.coeff n)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_applyFunctionalToCoeffs, Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
  have hcomp : (algebraMap F K).comp (Int.castRingHom F) = Int.castRingHom K := RingHom.ext_int _ _
  rw [hsum]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
  have h1 := Ideal.mem_map_of_mem (map (algebraMap F K)) (hf (b.coord i))
  have hMapComp : (map (algebraMap F K)).comp (map (Int.castRingHom F)) =
      (map (Int.castRingHom K) : MvPolynomial ι ℤ →+* MvPolynomial ι K) :=
    RingHom.ext fun q => by rw [RingHom.comp_apply, map_map, hcomp]
  rwa [Ideal.map_map, hMapComp] at h1

private theorem mem_map_zmod_of_saturated {ι : Type*} (p : ℕ) (J : Ideal (MvPolynomial ι ℤ))
    (Δ : MvPolynomial ι ℤ) (hIndexJ : ∀ a, Δ * a ∈ J → a ∈ J)
    (hL : ∀ a, (p : MvPolynomial ι ℤ) * a ∈ J ⊔ Ideal.span {Δ} →
      a ∈ J ⊔ Ideal.span {Δ})
    (h : MvPolynomial ι (ZMod p))
    (hh : map (Int.castRingHom (ZMod p)) Δ * h ∈ J.map (map (Int.castRingHom (ZMod p)))) :
    h ∈ J.map (map (Int.castRingHom (ZMod p))) := by
  have hsurj : Function.Surjective (map (σ := ι) (Int.castRingHom (ZMod p))) :=
    map_surjective _ ZMod.intCast_surjective
  obtain ⟨f, rfl⟩ := hsurj h
  rw [← map_mul] at hh
  obtain ⟨j, hj, hJMap⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hh
  obtain ⟨g, hg⟩ := exists_mul_of_map_zmod_eq_zero p (Δ * f - j) (by rw [map_sub, hJMap, sub_self])
  have hGMem : g ∈ J ⊔ Ideal.span {Δ} := hL g (by
    rw [← hg]
    exact Submodule.sub_mem _
      (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨f, mul_comm _ _⟩))
      (Ideal.mem_sup_left hj))
  obtain ⟨j', hj', d, hd, rfl⟩ := Submodule.mem_sup.mp hGMem
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hd
  have hfe : f - (p : MvPolynomial ι ℤ) * e ∈ J := hIndexJ _ (by
    have h1 : Δ * (f - (p : MvPolynomial ι ℤ) * e) = j + (p : MvPolynomial ι ℤ) * j' := by
      linear_combination hg
    rw [h1]
    exact add_mem hj (J.mul_mem_left _ hj'))
  have hp0 : map (Int.castRingHom (ZMod p)) (p : MvPolynomial ι ℤ) = 0 := by
    rw [map_natCast, ← map_natCast (C : ZMod p →+* MvPolynomial ι (ZMod p)), ZMod.natCast_self,
      map_zero]
  have h2 : map (Int.castRingHom (ZMod p)) f =
      map (Int.castRingHom (ZMod p)) (f - (p : MvPolynomial ι ℤ) * e) := by
    rw [map_sub, map_mul, hp0, zero_mul, sub_zero]
  rw [h2]
  exact Ideal.mem_map_of_mem _ hfe

theorem uniform_saturation_exponent : uniformSaturationExponent := by
  intro ι κ _ _ G Δ
  classical
  set I : Ideal (MvPolynomial ι ℤ) := Ideal.span (Set.range G) with hI
  obtain ⟨T, hT⟩ := colon_chain_stabilizes I (fun n => Δ ^ n) fun n m h => pow_dvd_pow Δ h
  set J : Ideal (MvPolynomial ι ℤ) :=
    Submodule.comap (LinearMap.mulLeft (MvPolynomial ι ℤ) (Δ ^ T)) I with hJDef2
  have hSaturation : ∀ a, a ∈ J ↔ Δ ^ T * a ∈ I := fun a => by
    simp only [J, Submodule.mem_comap, LinearMap.mulLeft_apply]
  have hSaturated2 : ∀ a, Δ * a ∈ J → a ∈ J := fun a ha => by
    rw [hSaturation] at ha ⊢
    refine hT (T + 1) (Nat.le_succ T) a ?_
    rwa [pow_succ, mul_assoc]
  have hIJ : I ≤ J := fun a ha => (hSaturation a).mpr (I.mul_mem_left _ ha)
  obtain ⟨N, hN⟩ := colon_chain_stabilizes (J ⊔ Ideal.span {Δ})
    (fun n => ((Nat.factorial n : ℕ) : MvPolynomial ι ℤ))
    fun n m h => Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)
  refine ⟨T, N, fun p _ hPFact K _ _ f ⟨s, hs⟩ => ?_⟩
  have hp : p.Prime := Fact.out
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hLp : ∀ a, (p : MvPolynomial ι ℤ) * a ∈ J ⊔ Ideal.span {Δ} →
      a ∈ J ⊔ Ideal.span {Δ} := by
    intro a ha
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hp.pos (le_refl p)
    have h1 : ((Nat.factorial p : ℕ) : MvPolynomial ι ℤ) * a ∈ J ⊔ Ideal.span {Δ} := by
      rw [hk, Nat.cast_mul, mul_comm (p : MvPolynomial ι ℤ), mul_assoc]
      exact Ideal.mul_mem_left _ _ ha
    have h2 := hN p hPFact.le a h1
    have hcop : IsCoprime (p : ℤ) (Nat.factorial N : ℤ) := Nat.isCoprime_iff_coprime.mpr
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (by rw [hp.dvd_factorial]; omega))
    obtain ⟨u, v, huv⟩ := hcop
    have hC : C u * (p : MvPolynomial ι ℤ) +
        C v * ((Nat.factorial N : ℕ) : MvPolynomial ι ℤ) = 1 := by
      have h3 := congrArg (C : ℤ →+* MvPolynomial ι ℤ) huv
      simpa only [map_add, map_mul, map_natCast, map_one] using h3
    have h4 : a = C u * ((p : MvPolynomial ι ℤ) * a) +
        C v * (((Nat.factorial N : ℕ) : MvPolynomial ι ℤ) * a) := by
      linear_combination (-a) * hC
    rw [h4]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ h2)
  have hSpanMap : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      I.map (map (Int.castRingHom K)) := by
    rw [hI, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hSpanMap] at hs ⊢
  have hDeltaMul : ∀ y, map (Int.castRingHom K) Δ * y ∈ J.map (map (Int.castRingHom K)) →
      y ∈ J.map (map (Int.castRingHom K)) := fun y hy =>
    mem_map_of_forall_functional (F := ZMod p) J y fun φ =>
      mem_map_zmod_of_saturated p J Δ hSaturated2 hLp _ (by
        rw [← applyFunctionalToCoeffs_int_mul]
        exact applyFunctionalToCoeffs_mem_map φ J hy)
  have hf : ∀ t, map (Int.castRingHom K) Δ ^ t * f ∈ J.map (map (Int.castRingHom K)) →
      f ∈ J.map (map (Int.castRingHom K)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc] at ht
      exact ih (hDeltaMul _ ht)
  have hMapApplied := hf s (Ideal.map_mono hIJ hs)
  have hSpanMulLe : Ideal.span {Δ ^ T} * J ≤ I :=
    Ideal.span_singleton_mul_le_iff.mpr fun z hz => (hSaturation z).mp hz
  have h5 := Ideal.map_mono (f := map (Int.castRingHom K)) hSpanMulLe
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow] at h5
  exact h5 (Ideal.mul_mem_mul (Ideal.subset_span rfl) hMapApplied)

end ArithmeticCore.AbelianHeights2
