/- Reading edition
Shows that summing a Frobenius-invariant function over homomorphisms with a fixed kernel
gives its value at one representative multiplied by the residue degree.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.FrobeniusKernelFibers
open AuxiliaryTheory ZeroEstimates.Field

open Classical in
theorem sum_same_kernel_eq_degree_mul {O : Type} [CommRing O] {P : Nat.Primes} (s : Finset (O →+* algClosureZMod P))
    (hs : ∀ ι, ι ∈ s) (ι : O →+* algClosureZMod P) {f : ℕ} (hcard : Nat.card (O ⧸ RingHom.ker ι) = (P : ℕ) ^ f)
    (g : (O →+* algClosureZMod P) → ℝ)
    (hg : ∀ ι₁ ι₂ : O →+* algClosureZMod P, (∀ x, ι₂ x = ι₁ x ^ (P : ℕ)) → g ι₂ = g ι₁) :
    ∑ ι' ∈ s.filter (fun ι' => RingHom.ker ι' = RingHom.ker ι), g ι' = f * g ι := by
  set p : ℕ := (P : ℕ) with hPEq9
  haveI hpf : Fact p.Prime := ⟨P.2⟩
  haveI : NeZero p := ⟨hpf.out.ne_zero⟩
  haveI : ExpChar (algClosureZMod P) p := ExpChar.prime hpf.out
  set I := RingHom.ker ι with hI
  let h : ℕ → (O →+* algClosureZMod P) := fun j => (iterateFrobenius (algClosureZMod P) p j).comp ι
  have hFrobIter : ∀ j x, h j x = ι x ^ p ^ j := fun j x => rfl
  have hKerEq : ∀ j, RingHom.ker (h j) = I := by
    intro j
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, hFrobIter]
    exact pow_eq_zero_iff (pow_ne_zero _ hpf.out.ne_zero)
  have hg' : ∀ j, g (h j) = g ι := by
    intro j
    induction j with
    | zero => congr 1; ext x; simp [hFrobIter]
    | succ j ih =>
      rw [← ih]
      apply hg
      intro x
      rw [hFrobIter, hFrobIter, pow_succ, pow_mul]
  haveI : I.IsPrime := RingHom.ker_isPrime ι
  haveI hfin : Finite (O ⧸ I) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact pow_ne_zero _ hpf.out.ne_zero
  haveI : IsDomain (O ⧸ I) := Ideal.Quotient.isDomain I
  haveI : I.IsMaximal := Ideal.Quotient.maximal_of_isField I (Finite.isField_of_domain _)
  letI : Field (O ⧸ I) := Ideal.Quotient.field I
  letI : Fintype (O ⧸ I) := Fintype.ofFinite _
  have hQuotCard : Fintype.card (O ⧸ I) = p ^ f := by rw [← Nat.card_eq_fintype_card, hcard]
  let ιb : (O ⧸ I) →+* algClosureZMod P := Ideal.Quotient.lift I ι (fun a ha => (RingHom.mem_ker).1 ha)
  have hQuotientLift : ∀ x, ιb (Ideal.Quotient.mk I x) = ι x := fun x => Ideal.Quotient.lift_mk _ _ _
  haveI : CharP (O ⧸ I) p := RingHom.charP ιb ιb.injective p
  letI : Algebra (ZMod p) (O ⧸ I) := ZMod.algebra _ p
  haveI : FiniteDimensional (ZMod p) (O ⧸ I) := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod p) (O ⧸ I) = f := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := O ⧸ I)
    rw [hQuotCard, ZMod.card] at h1
    exact (Nat.pow_right_injective hpf.out.two_le h1).symm
  have hdist : ∀ a b, a < b → b < f → h a ≠ h b := by
    intro a b hab hbf heq
    set m := b - a with hm
    have hm0 : m ≠ 0 := by omega
    have hmf : m < f := by omega
    have hfix : ∀ y : O ⧸ I, y ^ p ^ m = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply ιb.injective
      rw [map_pow, hQuotientLift]
      have e1 : ι x ^ p ^ a = ι x ^ p ^ b := by rw [← hFrobIter, ← hFrobIter, heq]
      have e2 : ι x ^ p ^ b = iterateFrobenius (algClosureZMod P) p a (ι x ^ p ^ m) := by
        rw [iterateFrobenius_def, ← pow_mul, ← pow_add, show m + a = b by omega]
      rw [e2, ← iterateFrobenius_def (R := algClosureZMod P) (p := p) (n := a) (ι x)] at e1
      exact ((iterateFrobenius (algClosureZMod P) p a).injective e1).symm
    have hPolyNeZero : (Polynomial.X ^ p ^ m - Polynomial.X : Polynomial (O ⧸ I)) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero (O ⧸ I) hm0 hpf.out.one_lt
    have hsub : (Finset.univ : Finset (O ⧸ I)).val ⊆
        (Polynomial.X ^ p ^ m - Polynomial.X : Polynomial (O ⧸ I)).roots := by
      intro y _
      rw [Polynomial.mem_roots hPolyNeZero]
      simp [hfix y]
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq (O ⧸ I) hm0 hpf.out.one_lt, Finset.card_univ,
      hQuotCard] at hle
    exact absurd hle (not_le.2 (Nat.pow_lt_pow_right hpf.out.one_lt hmf))
  have hinj : Set.InjOn h (Finset.range f : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (hdist a b hlt hb)
    · exact heq
    · exact absurd hab.symm (hdist b a hgt ha)
  let toAlgHom2 : ((O ⧸ I) →+* algClosureZMod P) → ((O ⧸ I) →ₐ[ZMod p] algClosureZMod P) := fun φ =>
    { φ with
      commutes' := fun r => RingHom.congr_fun
        (Subsingleton.elim (φ.comp (algebraMap (ZMod p) (O ⧸ I))) (algebraMap (ZMod p) (algClosureZMod P))) r }
  let F : ((O ⧸ I) →ₐ[ZMod p] algClosureZMod P) → (O →+* algClosureZMod P) := fun ψ =>
    ψ.toRingHom.comp (Ideal.Quotient.mk I)
  have hFilterSubsetImage : s.filter (fun ι' => RingHom.ker ι' = I) ⊆ Finset.image F Finset.univ := by
    intro ι' hι'
    rw [Finset.mem_filter] at hι'
    rw [Finset.mem_image]
    have hH : ∀ a ∈ I, ι' a = 0 := fun a ha => by
      rw [← hι'.2] at ha; exact (RingHom.mem_ker).1 ha
    refine ⟨toAlgHom2 (Ideal.Quotient.lift I ι' hH), Finset.mem_univ _, ?_⟩
    ext x
    exact Ideal.Quotient.lift_mk I ι' hH
  have hKerFiberCard : (s.filter (fun ι' => RingHom.ker ι' = I)).card ≤ f := by
    refine (Finset.card_le_card hFilterSubsetImage).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, AlgHom.card, hfr]
  have hT : (Finset.range f).image h ⊆ s.filter (fun ι' => RingHom.ker ι' = I) := by
    intro ι' hι'
    rw [Finset.mem_image] at hι'
    obtain ⟨j, _, rfl⟩ := hι'
    rw [Finset.mem_filter]
    exact ⟨hs _, hKerEq j⟩
  have hTcard : ((Finset.range f).image h).card = f := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hImageEqFilter : (Finset.range f).image h = s.filter (fun ι' => RingHom.ker ι' = I) :=
    Finset.eq_of_subset_of_card_le hT (by rw [hTcard]; exact hKerFiberCard)
  rw [← hImageEqFilter, Finset.sum_image hinj]
  simp only [hg', Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ZeroEstimates.Field.FrobeniusKernelFibers
