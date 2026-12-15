/- Reading edition
Rewrites sums of logarithmic norms over finite places indexed by height-one primes. Then
several imported inputs are combined to prove the equivalence of the different height
statement formulations.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace HeightStatementEquivalence
open NumberField IsDedekindDomain

theorem finite_place_mass_eq_sum_log_abs_norm {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    primeSum2 (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum2, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem primeSum_image_mk {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeSum2 ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [finite_place_mass_eq_sum_log_abs_norm, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem riemann_roch_genus_unique2 (hF : GenusAndRegularFormsDimension) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : HasRiemannRochGenus k K g) (h' : HasRiemannRochGenus k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end HeightStatementEquivalence

theorem height_statement_equivalence_proof : FinalCurveInputsOfGenusAndReduction := by
  classical
  intro hFG hTRpow hW hWeakBound hCE hClosure hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht hHeight m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have hGenusEq : C.genus2 = g :=
      HeightStatementEquivalence.riemann_roch_genus_unique2 hFG (hW F C).2.2.1 ((hTRpow F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (hWeakBound F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have hReduction58 : C.IsGoodOutside2 (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (hTRpow F C.field K e g).2.1 _ (hHeight _ hw)
      rw [← hGenusEq] at hr'
      exact (hClosure F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr hGenusEq hx hReduction58 m hm
    rwa [(hTRpow F C.field K e g).2.2 j, ← HeightStatementEquivalence.finite_place_mass_eq_sum_log_abs_norm] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx hReduction58 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [HeightStatementEquivalence.primeSum_image_mk] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (hClosure F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (hReduction58 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end ArithmeticCore.SmoothCurveData
