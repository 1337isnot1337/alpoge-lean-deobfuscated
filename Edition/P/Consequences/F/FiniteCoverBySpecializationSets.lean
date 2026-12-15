/- Reading edition
Uses prime ideals in normalized affine charts to cover any set of points by finitely many
specialization sets of points satisfying its homogeneous relations.
-/

module
public import P.Consequences.S.SpecialisationRelationLemmas

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
open MvPolynomial importedLogForms
variable (S : ProductCompatibility)

private theorem aeval_rep_eq_zero_iff_of_isHomogeneous3 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.RationalPoint2 L}
    {x : Fin (S.r + 1) → L} (h : P.Has2 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := RationalPoint2.Has2.exists_finite_approx_smul h (RationalPoint2.has_rep P)
  rw [hx, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem exists_field_point_of_vanishingIdeal_le_prime (A : Set (S.G.RationalPoint2 S.E)) (o : Fin (S.r + 1)) (ho : S.ω.Λ o = ∅)
    (P : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [P.IsPrime]
    (hA : vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.Has2 x} ≤ P) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K) (_ : IsScalarTower S.k S.E K)
      (η : S.G.RationalPoint2 K), S.zariskiDominated A η ∧
      ∀ (p : S.G.RationalPoint2 S.E) (x : Fin (S.r + 1) → S.E), p.Has2 x → x o = 1 →
        P ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.specialisations η := by
  let B := MvPolynomial (Fin (S.r + 1)) S.E ⧸ P
  let ξ : Fin (S.r + 1) → FractionRing B := fun l => algebraMap B (FractionRing B) (Ideal.Quotient.mk P (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap B (FractionRing B) (Ideal.Quotient.mk P q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E B (FractionRing B)).comp (Ideal.Quotient.mkₐ S.E P) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ P := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective B (FractionRing B)), Ideal.Quotient.eq_zero_iff_mem]
  have hEvalZero : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      (∀ p ∈ A, ∀ x : Fin (S.r + 1) → S.E, p.Has2 x → x o = 1 → aeval x q = 0) → aeval ξ q = 0 :=
    fun q hq => (hξ q).2 (hA fun x ⟨hxo, p, hp, hx⟩ => hq p hp x hx hxo)
  have hXiBase : ξ o = 1 := by
    have := hEvalZero (X o - 1) fun p _ x _ hxo => by simp [hxo]
    simpa [sub_eq_zero] using this
  have hXiRoot : ∀ i, aeval ξ (S.ρ i) = 0 := fun i => by
    rw [← aeval_map_algebraMap S.E]
    exact hEvalZero _ fun p _ x hx _ => by rw [aeval_map_algebraMap]; exact hx.satisfies_equations S.homogeneous i
  obtain ⟨η, hη⟩ := RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hXiRoot ⟨o, ho, by rw [hXiBase]; exact one_ne_zero⟩
  refine ⟨FractionRing B, inferInstance, inferInstance, inferInstance, inferInstance, η,
    fun q e hq hA' => ?_, fun p x hx hxo hP => ?_⟩
  · rw [aeval_rep_eq_zero_iff_of_isHomogeneous3 S hη hq]
    exact hEvalZero q fun p hp x hx _ => (aeval_rep_eq_zero_iff_of_isHomogeneous3 S hx hq).1 (hA' p hp)
  · exact (RationalPoint2.specialises_iff_normalized_aeval hη hx hXiBase hxo).2 fun q hq => RingHom.mem_ker.1 (hP ((hξ q).1 hq))

theorem exists_embedInterval_eq (A : Set (S.G.RationalPoint2 S.E)) : ∃ (n : ℕ) (C : Fin n → Set (S.G.RationalPoint2 S.E)),
    (∀ p ∈ A, ∃ j, p ∈ C j) ∧ ∀ j, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.RationalPoint2 K), S.zariskiDominated A η ∧ C j = S.specialisations η := by
  classical
  let I : Fin (S.r + 1) → Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := fun o =>
    vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.Has2 x}
  let s : Set (Fin (S.r + 1) × Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :=
    {t | S.ω.Λ t.1 = ∅ ∧ t.2 ∈ (I t.1).minimalPrimes}
  have hs : s.Finite := by
    refine (Set.finite_iUnion fun o =>
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I o)).image (Prod.mk o)).subset ?_
    rintro ⟨o, P⟩ ⟨-, hP⟩
    exact Set.mem_iUnion.2 ⟨o, P, hP, rfl⟩
  have hgen : ∀ t : s, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.RationalPoint2 K), S.zariskiDominated A η ∧
      ∀ (p : S.G.RationalPoint2 S.E) (x : Fin (S.r + 1) → S.E), p.Has2 x → x t.1.1 = 1 →
        t.1.2 ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.specialisations η := fun t =>
    haveI := t.2.2.1.1
    exists_field_point_of_vanishingIdeal_le_prime S A t.1.1 t.2.1 t.1.2 t.2.2.1.2
  choose K hK hk hE hT η hClosed4 hloc using hgen
  haveI := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n, fun j => S.specialisations (η (e.symm j)), fun p hp => ?_,
    fun j => ⟨K (e.symm j), hK _, hk _, hE _, hT _, η (e.symm j), hClosed4 _, rfl⟩⟩
  obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := RationalPoint2.exists_normalized_rep S.homogeneous p
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E)).IsPrime := RingHom.ker_isPrime _
  have hle : I o ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
    fun q hq => RingHom.mem_ker.2 (hq x ⟨hxo, p, hp, hx⟩)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨e ⟨(o, P), ho, hP⟩, ?_⟩
  show p ∈ S.specialisations (η (e.symm (e ⟨(o, P), ho, hP⟩)))
  rw [Equiv.symm_apply_apply]
  exact hloc _ p x hx hxo hPx

end ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
