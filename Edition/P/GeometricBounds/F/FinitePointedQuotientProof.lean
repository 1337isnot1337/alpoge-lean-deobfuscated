/- Reading edition
Proves that quotients by products of point kernels have dimension equal to the number of
points and that small fibers force a double point, using multiset and kernel comparisons.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.C.ColengthOfProductsOfPointIdeals
import P.GeometricBounds.P.PolynomialBasisFiberQuotients

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open LaurentBasics (IsPolyBasis periodPoints2)

private theorem exists_points_of_kernels {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (t : Multiset (Ideal A)) (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
    ∃ s : Multiset (A →ₐ[ℂ] ℂ), (∀ x ∈ s, x ∈ S) ∧ (s.map fun x => RingHom.ker x) = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons P t ih =>
    obtain ⟨x, hx, rfl⟩ := ht P (Multiset.mem_cons_self P t)
    obtain ⟨s, hs, rfl⟩ := ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨x ::ₘ s, Multiset.forall_mem_cons.2 ⟨hx, hs⟩, Multiset.map_cons _ _ _⟩

private theorem eq_of_ker_le {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : RingHom.ker x ≤ RingHom.ker x') : x = x' := by
  ext y
  have : y - algebraMap ℂ A (x y) ∈ RingHom.ker x' := h (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

private theorem exists_double_of_card_lt {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card < Multiset.card s) : ∃ x, Multiset.replicate 2 x ≤ s := by
  by_contra hc
  push Not at hc
  have hnd : s.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra hx
    exact hc x (Multiset.le_count_iff_replicate_le.1 (by omega))
  rw [Multiset.toFinset_card_of_nodup hnd] at h
  exact lt_irrefl _ h

theorem quotient_rank_and_ramification : QuotientRankAndRamification := by
  classical
  intro A k φ b hb hA
  have := hb.isDedekindDomain_of_integrallyClosed hA
  have hSubNe : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.aeval_injective (by simpa using h))
  have hKerNeBot : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    hSubNe (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  refine ⟨fun l => ?_, fun β hk => ?_⟩
  · have h := LaurentBasics.rank_quotient_prod_ker_eq_card (l : Multiset (A →ₐ[ℂ] ℂ)) fun x _ => hKerNeBot x
    rwa [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card] at h
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using hSubNe β
  obtain ⟨s, hs, hst⟩ := exists_points_of_kernels (S := periodPoints2 φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.exists_periodPoint_ker_eq β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have hProdKer : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : Multiset.card s = k := by
    have h := LaurentBasics.rank_quotient_prod_ker_eq_card s fun x _ => hKerNeBot x
    rw [hProdKer, hb.fiber_quotient_rank_eq] at h
    exact_mod_cast h.symm
  have hRootSet : periodPoints2 φ β = s.toFinset := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hs x (Multiset.mem_toFinset.1 hx)⟩
    have hle : (s.map fun x => RingHom.ker x).prod ≤ RingHom.ker x := by
      rw [hProdKer, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, show x φ = β from hx]
      simp
    obtain ⟨x', hx', h⟩ := ((RingHom.ker_isPrime x).multiset_prod_map_le _).1 hle
    exact Multiset.mem_toFinset.2 (eq_of_ker_le h ▸ hx')
  rw [hRootSet, Set.ncard_coe_finset, ← hcard] at hk
  obtain ⟨x, hx⟩ := exists_double_of_card_lt hk
  refine ⟨x, ?_⟩
  have e2 : ((Multiset.replicate 2 x).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 2 := by
    simp [pow_two]
  rw [← e2, ← Ideal.dvd_span_singleton, ← hProdKer]
  exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hx)

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
