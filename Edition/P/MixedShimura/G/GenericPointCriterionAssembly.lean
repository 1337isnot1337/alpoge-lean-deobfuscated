/- Reading edition
Combines a countable generic point hypothesis and a level three special set specification
to prove a criterion on polynomials defined over a subfield vanishing at generic points.
-/

import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.A.AlgebraicMatroidRankOverSubfields

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.FieldDegreeStatement
open Set MvPolynomial Filter

theorem over_iff_exists_map_eq {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, MvPolynomial.map (algebraMap K ℂ) Q = P := by
  refine ⟨fun h => mem_range_map_iff_coeffs_subset.2 fun z hz => ?_, ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    exact ⟨⟨_, h m⟩, rfl⟩
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]
    exact (Q.coeff m).2

theorem generic_criterion_of_specs (gen : Siegel2.F.GenericPointOverCountable) (spec : Siegel2.F.LevelThreeSpecialSetSpec) : TaggedLimitProperty := by
  classical
  intro κ _ K 𝒰 x hK
  refine ⟨?_, fun ξ hξ => ?_⟩
  · obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial κ ℂ), ∀ P, P ∈ I ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0 :=
      ⟨⟨⟨⟨{P | ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0}, fun a b => (a.and b).mono fun m h => by
        rw [map_add, h.1, h.2, add_zero]⟩, by simp⟩, fun c P a => a.mono fun m h => by
          rw [smul_eq_mul, map_mul, h, mul_zero]⟩, fun _ => .rfl⟩
    obtain ⟨ξ, h1, h2⟩ := gen κ I K ⟨(Ideal.ne_top_iff_one I).2 (by simpa [hI] using 𝒰.neBot.ne), by
      simp only [hI, map_mul, mul_eq_zero]; exact fun h => Ultrafilter.eventually_or.1 h⟩ (countable_coe_iff.1 hK)
    exact ⟨ξ, fun P hP => ⟨fun h => (hI P).1 (h2 P hP h), fun h => h1 P ((hI P).2 h)⟩⟩
  have hEventuallyPreservesZeros : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0 := by
    obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial κ ℂ)
      {P : MvPolynomial κ ℂ | Over K P ∧ eval ξ P = 0}).1 (IsNoetherian.noetherian _)
    refine ((eventually_all_finset s).2 fun P hP => (hξ P (s1 hP).1).1 (s1 hP).2).mono fun m h P a b => ?_
    exact (s2.trans_le (Submodule.span_le.2 h : _ ≤ RingHom.ker (eval (x m)))) (Submodule.subset_span ⟨a, b⟩)
  refine ⟨hEventuallyPreservesZeros, fun κ' _ υ hUpsilonSpec => ?_⟩
  simp only [isAlgebraic_sup_closure_iff_adjoin] at hUpsilonSpec
  have ev : ∀ {σ : Type} (z : σ → ℂ) (Q : MvPolynomial σ K), eval z (MvPolynomial.map (algebraMap K ℂ) Q) = aeval z Q :=
    fun z Q => eval_map _ _ _
  obtain ⟨π, hPiSurjective, hPiSpec⟩ : ∃ π : MvPolynomial κ K →+* Algebra.adjoin K (range ξ), Function.Surjective π ∧
      ∀ Q, (π Q : ℂ) = aeval ξ Q := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨(aeval ξ).rangeRestrict.toRingHom, (aeval ξ).rangeRestrict_surjective, fun _ => rfl⟩
  generalize Algebra.adjoin K (range ξ) = B at hUpsilonSpec π hPiSurjective hPiSpec
  have nz : ∀ Q, π Q ≠ 0 → ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q ≠ 0 := fun Q h =>
    Ultrafilter.eventually_not.2 fun c => h (Subtype.ext ((hPiSpec Q).trans ((ev ξ Q).symm.trans
      ((hξ _ (over_iff_exists_map_eq.2 ⟨Q, rfl⟩)).2 (by simpa only [ev] using c)))))
  obtain ⟨u, hu⟩ : ∃ u : κ' → Algebra.adjoin B (range υ), ∀ k, (u k : ℂ) = υ k :=
    ⟨fun k => ⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, fun _ => rfl⟩
  have al : Algebra.adjoin B (range υ) ≤ Subalgebra.algebraicClosure B ℂ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact hUpsilonSpec k)
  have hAdjoinFiniteType : Algebra.FiniteType B (Algebra.adjoin B (range υ)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range υ, rfl⟩)
  generalize Algebra.adjoin B (range υ) = R at u hu al hAdjoinFiniteType
  obtain ⟨D, hDSpec, hD⟩ := spec B R (fun a b h => Subtype.ext (congrArg (fun t : R => (t : ℂ)) h)) 1 one_ne_zero
  obtain ⟨D, rfl⟩ := hPiSurjective D
  have ex : ∀ m, ∃ ψ : R →+* ℂ, ((∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧ aeval (x m) D ≠ 0) →
      ∀ Q, ψ (algebraMap B R (π Q)) = aeval (x m) Q := fun m => by
    by_cases h : (∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧ aeval (x m) D ≠ 0
    · have e := π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hPiSurjective)
        ⟨(aeval (R := K) (x m)).toRingHom, fun Q hQ => (ev _ Q).symm.trans (h.1 _ (over_iff_exists_map_eq.2 ⟨Q, rfl⟩)
          ((ev ξ Q).trans ((hPiSpec Q).symm.trans (congrArg Subtype.val hQ))))⟩
      obtain ⟨ψ, -, hψ⟩ := hD ℂ _ ((e D).trans_ne h.2)
      exact ⟨ψ, fun _ Q => (hψ _).trans (e Q)⟩
    · exact ⟨R.val.toRingHom, fun c => absurd c h⟩
  choose ψ hψ using ex
  have good := (hEventuallyPreservesZeros.and (nz D hDSpec)).mono hψ
  refine ⟨fun m k => ψ m (u k), fun P hP => ?_⟩
  obtain ⟨Q, rfl⟩ := over_iff_exists_map_eq.1 hP
  have val : ∀ (f : R →+* ℂ) (z : κ → ℂ), (∀ Q, f (algebraMap B R (π Q)) = aeval z Q) →
      f (eval₂Hom ((algebraMap B R).comp (π.comp C)) (Sum.elim (fun k => algebraMap B R (π (X k))) u) Q) =
        aeval (Sum.elim z fun k => f (u k)) Q := fun f z h => by
    clear hP
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using h (C a)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, eval₂Hom_X', aeval_X]
      rcases i with i | i
      · exact congrArg _ ((h (X i)).trans (aeval_X _ _))
      · rfl
  have v0 := val R.val.toRingHom ξ hPiSpec
  rw [show (fun k => R.val.toRingHom (u k)) = υ from funext hu] at v0
  have v1 := good.mono fun m h => And.intro h (val (ψ m) (x m) h)
  generalize (eval₂Hom ((algebraMap B R).comp (π.comp C)) (Sum.elim (fun k => algebraMap B R (π (X k))) u) Q) = t at v0 v1
  simp only [ev, ← v0]
  refine ⟨fun h => v1.mono fun m e => by rw [← e.2, show t = 0 from Subtype.ext h, map_zero], fun h => by_contra fun c => ?_⟩
  obtain ⟨b, hBNeZero, s, hs⟩ := ((isAlgebraic_algebraMap_iff (S := R) (A := ℂ) Subtype.val_injective).1
    (al t.2)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun e => c (by rw [e, map_zero]))
  obtain ⟨b, rfl⟩ := hPiSurjective b
  obtain ⟨m, h1, h2, h3⟩ := (h.and (v1.and (nz b hBNeZero))).exists
  exact h3 (by rw [← h2.1, hs, map_mul, h2.2, h1, zero_mul])

end MixedShimura2.FieldDegreeStatement
