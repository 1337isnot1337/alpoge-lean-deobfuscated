/- Reading edition
Shows a presentation with one more generator than relations gives a finite type algebra,
and characterizes formal smoothness at a localized prime by the canonical derivation not
landing in the prime.
-/

import P.SurfaceInequalities.R.RankOneKaehlerDifferentials
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
open KaehlerDifferential SmoothCurveData

lemma finiteType_of_presentation (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R LocRing B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing LocRing] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A LocRing] [Algebra LocRing K] [IsScalarTower A LocRing K] [Algebra.FormallyUnramified A LocRing]
  [Algebra R LocRing] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra LocRing S] [IsScalarTower R LocRing S] [Algebra S K] [IsScalarTower LocRing S K] [IsFractionRing S K]

include A E in
theorem formally_smooth_iff_exists_deriv_not_mem (M : Submonoid R) [IsLocalization M LocRing] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : WeightedCopyFamily.IndependentDerivationsAtDualisingZero) (sub : WeightedCopyFamily.SmoothLocusOfJacobianDerivation)
    (d : Derivation R B B) (hd : IsDualising2 d) :
    Algebra.FormallySmooth LocRing S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R LocRing := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := finiteType_of_presentation R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let diffEquiv := LinearEquiv.ofBijective _ (kaehler_map_bijective_of_unramified R LocRing S)
    have : Module.Finite S Ω[S⁄LocRing] := Module.Finite.equiv diffEquiv
    have hK : Module.finrank K Ω[K⁄LocRing] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (kaehler_map_bijective_of_unramified A LocRing K)).finrank_eq]
      exact finrank_kaehler_base_eq_one A E K hE
    obtain ⟨ω, hω⟩ := exists_kaehler_generator_of_smooth LocRing S K hK
    obtain ⟨ω', hOmegaEq⟩ := diffEquiv.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (diffEquiv x)
      exact ⟨c, diffEquiv.injective (by rw [map_smul, hOmegaEq, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, hRankSpec⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, hFirstExt⟩ := extend2 R B S _ d₁
    obtain ⟨D₂, hSecondExt⟩ := extend2 R B S _ d₂
    apply hRankSpec
    have := derivation_mul_eq_of_cyclic_differentials R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [hFirstExt, hFirstExt, hSecondExt, hSecondExt] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, hRSpec⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := hRSpec.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
