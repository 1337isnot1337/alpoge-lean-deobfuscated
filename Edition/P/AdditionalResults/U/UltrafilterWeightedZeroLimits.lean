/- Reading edition
Combines residue maps with ultrafilter limits to produce a nonzero tuple at which every
weighted homogeneous polynomial with eventually small valuation vanishes.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.W.WeightedHomogeneousSpecializations
import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
import P.AdditionalResults.R.ResidueReductionMapProperties

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.WeightedSpecialization
open MvPolynomial Filter BoundContext
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open DerivationHeights.ModPReduction.ResidueBasis

theorem hom {k K : Type} [Field k] [IsAlgClosed k] [Field K] (f : k →+* K) :
    ∃ (O : ValuationSubring K) (φ : k →+* O) (ξ : O →+* k), (∀ c, (φ c : K) = f c) ∧ ∀ c, ξ (φ c) = c := by
  let e : k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict.injective, f.rangeRestrict_surjective⟩
  obtain ⟨O, h, ξ, h1, -⟩ := exists_valuationSubring_extending_hom f.range e.symm.toRingHom
  refine ⟨O, f.codRestrict O.toSubring fun c => h ⟨c, rfl⟩, ξ, fun _ => rfl, fun c => ?_⟩
  exact (h1 (e c)).trans (e.symm_apply_apply c)

theorem exists_nonzero_common_zero_weighted {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (W : ValuationFamily k) (r : IntegralChangeOfBasis W) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ primesAtTop) (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → k)
    (h : ∀ a, ∀ᶠ p in U, maxValuation2 (W k p) (fun i => T p ⟨a, i⟩) = 1) : ∃ T' : (Σ a, Fin (n a)) → k, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [boundedStrip k Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ),
      P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap k Ω ∘ T p)) < 1) → P.eval (algebraMap k Ω ∘ T') = 0 := by
  haveI : boundedStrip k k := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField k k).algebraMap_mem a⟩
  have hm : ∀ c, ∀ᶠ p in U, c ∈ W k p := fun c => (r.mem k c).filter_mono hU
  have hT : ∀ v, ∀ᶠ p in U, T p v ∈ W k p := fun v => (h v.1).mono fun p e =>
    ((W k p).valuation_le_one_iff _).1 (le_of_le_of_eq
      (Finset.le_sup (f := fun i => (W k p).valuation (T p ⟨v.1, i⟩)) (Finset.mem_univ v.2)) e)
  obtain ⟨I, pr, hI⟩ := exists_prime_ideal_eventually_val_lt_one (W k) U T hm hT
  obtain ⟨O, φ, ξ, h1, h2⟩ := hom ((algebraMap _ I.ResidueField).comp (C : k →+* MvPolynomial (Σ a, Fin (n a)) k))
  obtain ⟨T', t0, t1⟩ := stageFactor (algebraMap _ I.ResidueField) O φ ξ h1 h2 fun a => by
    by_contra g
    have g1 : ∀ i : Fin (n a), ∀ᶠ p in U, (W k p).valuation (T p ⟨a, i⟩) < 1 := fun i => by
      have := (hI _).1 (Ideal.algebraMap_residueField_eq_zero.1 (not_not.1 (not_exists.1 g i)))
      simpa only [eval_X] using this
    obtain ⟨p, p1, p2⟩ := ((eventually_all.2 g1).and (h a)).exists
    exact ((Finset.sup_lt_iff (bot_le.trans_lt zero_lt_one)).2 fun i _ => p1 i).ne p2
  refine ⟨T', t0, fun Ω _ _ _ P d hP hPCond => ?_⟩
  obtain ⟨m, g, Q, li, hQ, ev⟩ := split (k := k) _ d P hP
  rw [ev]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t1 (Q i) d (hQ i) (Ideal.algebraMap_residueField_eq_zero.2 ((hI _).2 ?_)), zero_smul]
  filter_upwards [hPCond, (r.map k Ω (Algebra.ofId k Ω)).filter_mono hU, (r.ind k Ω (Fin m) g li).filter_mono hU,
    eventually_all.2 fun j => eventually_eval_mem2 (W k) U T hm hT (Q j)] with p a1 a2 a3 hModLt4
  obtain ⟨β, hβ⟩ := exists_matrixScaleBound_of_comap2 (algebraMap k Ω) a2
  letI : Corresponds (W k p) (W Ω p) := ⟨β, hβ⟩
  have z := (reduce_eq_zero_iff8 (((W Ω p).valuation_le_one_iff _).1 a1.le)).2 a1
  rw [ev, reduce_sum_smul2 g a3 _ _ fun j _ => hModLt4 j] at z
  exact (reduce_eq_zero_iff8 (hModLt4 i)).1
    (linearIndependent_iff'.1 a3 Finset.univ (fun j => residueImage2 (W k p) (eval (T p) (Q j))) z i (Finset.mem_univ i))

theorem componentBoundsAssembly_holds : UniformBounds2.UltralimitVanishing := fun W r U hU n T h => exists_nonzero_common_zero_weighted W r U hU n T h

end UniformBounds2.WeightedSpecialization
