/- Reading edition
Proves that in a normal curve, a fiber of the parameter missing two or more points
contains a triple point or two double points, using multiset counting and kernel ideals of
characters.
-/

import P.GeometricBounds.C.ColengthOfProductsOfPointIdeals
import P.GeometricBounds.P.PolynomialBasisFiberQuotients

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private theorem multiset_triple_or_two_doubles {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card + 1 < s.card) : ∃ x x', {x, x, x} ≤ s ∨ {x, x, x', x'} ≤ s := by
  have hc : 1 < (s - s.dedup).card := by
    rw [Multiset.card_sub (Multiset.dedup_le s), ← Multiset.card_toFinset]
    omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (zero_lt_one.trans hc)
  obtain ⟨x', hx'⟩ := Multiset.card_pos_iff_exists_mem.1
    (show 0 < ((s - s.dedup).erase x).card by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
  have h1 := Multiset.one_le_count_iff_mem.2 hx
  have h2 := Multiset.one_le_count_iff_mem.2 hx'
  rw [Multiset.count_sub, Multiset.count_dedup] at h1
  refine ⟨x, x', ?_⟩
  rcases eq_or_ne x' x with rfl | hNonzero
  · rw [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h2
    exact Or.inl (Multiset.le_count_iff_replicate_le.1 (show 3 ≤ _ by omega))
  · rw [Multiset.count_erase_of_ne hNonzero, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_of_mem_erase hx'))] at h2
    rw [ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h1
    refine Or.inr (Multiset.le_iff_count.2 fun y => ?_)
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> subst_vars <;> first | omega | exact absurd rfl hNonzero

private theorem exists_multiset_algHom_of_kernels {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)} (t : Multiset (Ideal A))
    (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
    ∃ s : Multiset (A →ₐ[ℂ] ℂ), (∀ x ∈ s, x ∈ S) ∧ (s.map fun x => RingHom.ker x) = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons P t ih =>
    obtain ⟨x, hx, rfl⟩ := ht P (Multiset.mem_cons_self P t)
    obtain ⟨s, hs, rfl⟩ := ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨x ::ₘ s, Multiset.forall_mem_cons.2 ⟨hx, hs⟩, Multiset.map_cons _ _ _⟩

private theorem algHom_eq_of_ker_le {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : RingHom.ker x ≤ RingHom.ker x') : x = x' := by
  ext y
  have : y - algebraMap ℂ A (x y) ∈ RingHom.ker x' := h (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

theorem degenerate_fiber_shape_holds : DegenerateFiberShape := by
  classical
  intro A k φ b β hb hA
  have := hb.isDedekindDomain_of_integrallyClosed hA
  have hNonzero : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.aeval_injective (by simpa using h))
  have hKerNeBot : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    hNonzero (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  have hKerCube : ∀ x : A →ₐ[ℂ] ℂ, (({x, x, x} : Multiset _).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 3 :=
    fun x => by simp [pow_succ, mul_assoc]
  have hKerSq : ∀ x x' : A →ₐ[ℂ] ℂ, (({x, x, x', x'} : Multiset _).map fun x => RingHom.ker x).prod =
      RingHom.ker x ^ 2 * RingHom.ker x' ^ 2 := fun x x' => by simp [pow_succ, mul_assoc]
  refine ⟨fun x x' => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [← hKerCube, rank_quotient_prod_ker_eq_card _ fun x _ => hKerNeBot x]
    simp
  · rw [← hKerSq, rank_quotient_prod_ker_eq_card _ fun x _ => hKerNeBot x]
    simp
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using hNonzero β
  obtain ⟨s, hs, hst⟩ := exists_multiset_algHom_of_kernels (S := periodPoints2 φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.exists_periodPoint_ker_eq β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have hProdKer : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : s.card = k := by
    have h := rank_quotient_prod_ker_eq_card s fun x _ => hKerNeBot x
    rw [hProdKer, hb.fiber_quotient_rank_eq] at h
    exact_mod_cast h.symm
  have hRootSet : periodPoints2 φ β = s.toFinset := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hs x (Multiset.mem_toFinset.1 hx)⟩
    have hle : (s.map fun x => RingHom.ker x).prod ≤ RingHom.ker x := by
      rw [hProdKer, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, show x φ = β from hx]
      simp
    obtain ⟨x', hx', h⟩ := ((RingHom.ker_isPrime x).multiset_prod_map_le _).1 hle
    exact Multiset.mem_toFinset.2 (algHom_eq_of_ker_le h ▸ hx')
  rw [hRootSet, Set.ncard_coe_finset, ← hcard] at hk
  obtain ⟨x, x', h⟩ := multiset_triple_or_two_doubles hk
  refine ⟨x, x', h.imp (fun h => ?_) fun h => ?_⟩
  · rw [← hKerCube, ← Ideal.dvd_span_singleton, ← hProdKer]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)
  · rw [← hKerSq, ← Ideal.dvd_span_singleton, ← hProdKer]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)

end ArithmeticCore.MilnorWood2.LaurentBasics
