/- Reading edition
Introduces polynomial systems vanishing on all componentwise rescalings of tuples, relates
them to substitution, and proves elimination of nonzero auxiliary variables via
constructibility and valuation-ring specialization arguments.
-/

import P.AdditionalResults.C.ConstructiblePropertiesOfPoints

set_option linter.unusedSectionVars false
namespace Transcendence.K

open MvPolynomial
variable {J K : Type} [Finite J] [Finite K] {ι : J → Type} {κ : K → Type}

noncomputable def scaledSubst {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) : MvPolynomial J R :=
  eval₂ (C.comp e) (fun x => X x.1 * C (P x.1 x.2)) m

theorem eval_scaledSubst {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) (c : J → R) :
    eval c (scaledSubst e P m) = eval₂ e (fun x => c x.1 * P x.1 x.2) m := by
  rw [scaledSubst, eval₂_comp_left]
  congr 1
  · ext; simp
  · funext x; simp

theorem map_scaledSubst {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (g : R →+* R')
    (e : A →+* R) (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) :
    MvPolynomial.map g (scaledSubst e P m) = scaledSubst (g.comp e) (fun j i => g (P j i)) m := by
  rw [scaledSubst, eval₂_comp_left, scaledSubst]
  congr 1
  · ext1; simp
  · funext x; simp

theorem vanishesOnScalings_of_scaledSubst_eq_zero {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω}
    (h : ∀ m ∈ S, scaledSubst e P m = 0) : VanishesOnScalings e S P := fun c m hm => by
  rw [← eval_scaledSubst, h m hm, map_zero]

theorem vanishesOnScalings_iff_scaledSubst {A Ω : Type} [CommRing A] [Field Ω] [Infinite Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    VanishesOnScalings e S P ↔ ∀ m ∈ S, scaledSubst e P m = 0 :=
  ⟨fun h m hm => MvPolynomial.funext fun c => by rw [eval_scaledSubst, h c m hm, map_zero], vanishesOnScalings_of_scaledSubst_eq_zero⟩

theorem vanishesOnScalings_iff_of_scale_invariant {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {Q : (∀ j, ι j → Ω) → Prop}
    (h : ∀ P, (∀ m ∈ S, eval₂ e (fun x => P x.1 x.2) m = 0) ↔ Q P)
    (k : ∀ P (c : J → Ω), Q P → Q fun j => c j • P j) (P : ∀ j, ι j → Ω) : VanishesOnScalings e S P ↔ Q P :=
  ⟨fun a => (h P).1 (by simpa using a 1), fun a c => (h _).2 (k P c a)⟩

theorem VanishesOnScalings.smul {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} (h : VanishesOnScalings e S P) (c : J → Ω) :
    VanishesOnScalings e S fun j => c j • P j := fun c' m hm => by
  simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using h (fun j => c' j * c j) m hm

theorem VanishesOnScalings.reduce2 {A R Ω Ω' : Type} [CommRing A] [CommRing R] [Field Ω] [Infinite Ω] [Field Ω']
    {f : R →+* Ω} (hf : Function.Injective f) (g : R →+* Ω') {e : A →+* R}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → R}
    (h : VanishesOnScalings (f.comp e) S fun j i => f (P j i)) : VanishesOnScalings (g.comp e) S fun j i => g (P j i) :=
  vanishesOnScalings_of_scaledSubst_eq_zero fun m hm => by
    have := vanishesOnScalings_iff_scaledSubst.1 h m hm
    rw [← map_scaledSubst, map_eq_zero_iff _ (map_injective f hf)] at this
    rw [← map_scaledSubst, this, map_zero]

theorem VanishesOnScalings.map {A Ω Ω' : Type} [CommRing A] [Field Ω] [Infinite Ω] [Field Ω'] (f : Ω →+* Ω')
    {e : A →+* Ω} {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    VanishesOnScalings (f.comp e) S (fun j i => f (P j i)) ↔ VanishesOnScalings e S P :=
  have := Infinite.of_injective f f.injective
  ⟨fun h => h.reduce2 f.injective (RingHom.id Ω),
    fun h => VanishesOnScalings.reduce2 (f := RingHom.id Ω) Function.injective_id f h⟩

theorem exists_valuationSubring_of_ker_le {R Ω : Type} [CommRing R] [Field Ω] (φ : R →+* Ω) (q : Ideal R) [q.IsPrime]
    (h : RingHom.ker φ ≤ q) : ∃ (V : ValuationSubring Ω) (ψ : R →+* V),
      V.subtype.comp ψ = φ ∧ ∀ x, x ∈ q ↔ ¬ IsUnit (ψ x) := by
  have hu : ∀ y : q.primeCompl, IsUnit (φ y) := fun y => isUnit_iff_ne_zero.2 fun k => y.2 (h k)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime q) hu)
  refine ⟨V, ((IsLocalization.lift hu).codRestrict V.toSubring hV).comp
    (algebraMap R (Localization.AtPrime q)), RingHom.ext fun x => IsLocalization.lift_eq hu x,
    fun x => ?_⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff ((IsLocalization.lift hu).codRestrict V.toSubring hV) _).symm

theorem exists_valuation_specialization {R : Type} [CommRing R] {p q : PrimeSpectrum R} (h : p.asIdeal ≤ q.asIdeal) :
    ∃ (Ω Ω' : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Field Ω') (_ : IsAlgClosed Ω')
      (V : ValuationSubring Ω) (φ : R →+* V) (g : V →+* Ω'),
      RingHom.ker (V.subtype.comp φ) = p.asIdeal ∧ RingHom.ker (g.comp φ) = q.asIdeal := by
  have hφ : RingHom.ker ((algebraMap p.asIdeal.ResidueField
      (AlgebraicClosure p.asIdeal.ResidueField)).comp (algebraMap R _)) = p.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]
  obtain ⟨V, ψ, h1, h2⟩ := exists_valuationSubring_of_ker_le _ q.asIdeal (hφ.le.trans h)
  refine ⟨_, AlgebraicClosure (IsLocalRing.ResidueField V), inferInstance, inferInstance,
    inferInstance, inferInstance, V, ψ,
    (algebraMap (IsLocalRing.ResidueField V) _).comp (IsLocalRing.residue V),
    (congrArg RingHom.ker h1).trans hφ, Ideal.ext fun x => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, map_eq_zero,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]

def hasNonzeroExtension {F Ω : Type} [CommRing F] [Field Ω] (e : F →+* Ω)
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) (P : ∀ j, ι j → Ω) : Prop :=
  ∃ Q : ∀ k, κ k → Ω, (∀ k, Q k ≠ 0) ∧ VanishesOnScalings e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) P Q)

theorem constructible_hasNonzeroExtension {F : Type} [CommRing F] [∀ k, Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    IsConstructiblePredicate fun _ _ e (x : (Σ j, ι j) → _) => hasNonzeroExtension e S fun j i => x ⟨j, i⟩ := by
  have d1 := (IsConstructiblePredicate.forall_finite fun k : K => (IsConstructiblePredicate.isConstructible_eq_zero (A := F)
      fun i : κ k => (Sum.inr ⟨k, i⟩ : (Σ j, ι j) ⊕ Σ k, κ k)).not2).conj2
    (IsConstructiblePredicate.hMemSet S (Sum.rec (motive := fun x => Sum.elim ι κ x → MvPolynomial ((Σ j, ι j) ⊕ Σ k, κ k) F)
      (fun j i => X (.inl ⟨j, i⟩)) fun k i => X (.inr ⟨k, i⟩)))
  have d2 := IsConstructiblePredicate.ex (A := F) (ι := Σ j, ι j) (κ := Σ k, κ k) (P := fun Ω _ e x y =>
    (∀ k, (fun i => y ⟨k, i⟩) ≠ 0) ∧ VanishesOnScalings e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω)
      (fun j i => x ⟨j, i⟩) fun k i => y ⟨k, i⟩)) (d1.congr fun Ω _ _ e x => by
        refine and_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
        funext z i
        rcases z with j | k <;> exact eval₂_X _ _ _)
  exact d2.congr fun Ω _ _ e x => ⟨fun ⟨y, h⟩ => ⟨_, h⟩, fun ⟨Q, h⟩ => ⟨fun x => Q x.1 x.2, h⟩⟩

theorem hasNonzeroExtension_specialize {F Ω Ω' : Type} [CommRing F] [Field Ω] [Infinite Ω] [Field Ω']
    [∀ k, Finite (κ k)] {S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)}
    (V : ValuationSubring Ω) (e : F →+* V) (g : V →+* Ω') (P : ∀ j, ι j → V)
    (h : hasNonzeroExtension (V.subtype.comp e) S fun j i => V.subtype (P j i)) :
    hasNonzeroExtension (g.comp e) S fun j i => g (P j i) := by
  obtain ⟨Q, hQZero2, hQ⟩ := h
  have : ∀ k, ∃ i, Q k i ≠ 0 ∧ ∀ i', (Q k i)⁻¹ * Q k i' ∈ V := fun k => by
    obtain ⟨i0, h0⟩ := Function.ne_iff.1 (hQZero2 k)
    have : Nonempty (κ k) := ⟨i0⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => V.valuation (Q k i)
    have n0 : Q k i ≠ 0 := fun z => h0 (by simpa [z] using hi i0)
    refine ⟨i, n0, fun i' => ?_⟩
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hi i') zero_le
  choose i n0 hi using this
  let W : ∀ x, Sum.elim ι κ x → V :=
    Sum.rec (motive := fun x => Sum.elim ι κ x → V) P fun k a => ⟨_, hi k a⟩
  have e1 : (fun x a => V.subtype (W x a)) =
      fun x => Sum.elim (1 : J → Ω) (fun k => (Q k (i k))⁻¹) x •
        Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) (fun j i => V.subtype (P j i)) Q x := by
    funext z a
    rcases z with j | k
    · exact (one_mul _).symm
    · rfl
  have h3 := VanishesOnScalings.reduce2 (S := S) (f := V.subtype) (e := e) Subtype.val_injective g (P := W)
    (by rw [e1]; exact hQ.smul _)
  refine ⟨fun k a => g ⟨_, hi k a⟩, fun k z => ?_, ?_⟩
  · have : g ⟨_, hi k (i k)⟩ = 0 := congrFun z (i k)
    rw [show (⟨_, hi k (i k)⟩ : V) = 1 from Subtype.ext (inv_mul_cancel₀ (n0 k)), map_one] at this
    exact one_ne_zero this
  · refine Eq.mp (congrArg _ ?_) h3
    funext z a
    rcases z with j | k <;> rfl

theorem VanishesOnScalings.elim {F : Type} [Field F] [∀ j, Finite (ι j)] [∀ k, Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) F), ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (e : F →+* Ω) (P : ∀ j, ι j → Ω), VanishesOnScalings e S' P ↔ ∃ Q : ∀ k, κ k → Ω, (∀ k, Q k ≠ 0) ∧
        VanishesOnScalings e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) P Q) := by
  obtain ⟨D, hD, h⟩ := constructible_hasNonzeroExtension S
  have h' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : MvPolynomial (Σ j, ι j) F →+* Ω)
      (p : PrimeSpectrum _), RingHom.ker ψ = p.asIdeal →
      (hasNonzeroExtension (ψ.comp C) S (fun j i => ψ (X ⟨j, i⟩)) ↔ p ∈ D) := fun Ω _ _ ψ p hp => by
    refine (h Ω (ψ.comp C) fun x => ψ (X x)).trans (iff_of_eq (congrArg _ (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker ?_) hp
    ext <;> simp
  have cl : IsClosed D := PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible
    (fun p q hpq hp => by
      obtain ⟨Ω, Ω', _, _, _, _, V, φ, g, h1, h2⟩ := exists_valuation_specialization (p := p) (q := q)
        ((PrimeSpectrum.le_iff_specializes p q).2 hpq)
      exact (h' Ω' _ q h2).1 (hasNonzeroExtension_specialize V (φ.comp C) g (fun j i => φ (X ⟨j, i⟩))
        ((h' Ω _ p h1).2 hp))) hD
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 cl
  obtain ⟨S', rfl⟩ := IsNoetherian.noetherian I
  refine ⟨S', fun Ω _ _ e => vanishesOnScalings_iff_of_scale_invariant (Q := hasNonzeroExtension e S) (fun P => ?_) ?_⟩
  · refine Iff.trans ?_ (h Ω e fun x => P x.1 x.2).symm
    erw [PrimeSpectrum.zeroLocus_span]
    rfl
  · rintro P c ⟨Q, hQZero2, hQ⟩
    refine ⟨Q, hQZero2, Eq.mp (congrArg _ ?_) (hQ.smul (Sum.elim c 1))⟩
    funext z
    rcases z with j | k
    · rfl
    · exact one_smul _ _

end Transcendence.K
