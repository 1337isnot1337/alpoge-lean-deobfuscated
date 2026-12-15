/- Reading edition
Shows that adding two decreasing profiles before forming a cone sum gives the box sum of
their cone sums for common nondegenerate residues.
-/

module
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ResidueConeAdditivity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

open Classical in
theorem cone_sum_add_profiles (P : Nat.Primes) {n : ℕ} {a a' : GaloisWeightFamily L} (ha : ∀ τ, IsDecreasingProfile n (a τ))
    (ha' : ∀ τ, IsDecreasingProfile n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o i => E i o) :
    (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n ((a + a') p.2) (E p)) =
      (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n (a p.2) (E p)) ⊞₂
        (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n (a' p.2) (E p)) := by
  have hu : ∀ p, Uniform2 (E p) := ((nondegenerate_family_iff (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold ZeroEstimates.Setup2.cone2
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.toBase5.sys P h7).exists_common_flat_orthogonal_cone (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), layeredDigitSum (w.toBase5.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), layeredDigitSum (w.toBase5.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (ha' p.2))
    have hSysAdd : ∀ p : Unit × (L ≃ₐ[ℚ] L), layeredDigitSum (w.toBase5.sys P h7) n (a p.2 + a' p.2) (E p) =
        layeredDigitSum (w.toBase5.sys P h7) n (a p.2) (E p) ⊞₂ layeredDigitSum (w.toBase5.sys P h7) n (a' p.2) (E p) :=
      fun p => ZeroEstimates.Cone.weighted_sum_add _ (ha p.2) (ha' p.2) (hu p)
    have e1 := ZeroEstimates.Core.shift_finsetBoxSum (w.toBase5.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => layeredDigitSum (w.toBase5.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := ZeroEstimates.Core.shift_finsetBoxSum (w.toBase5.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => layeredDigitSum (w.toBase5.sys P h7) n (a p.2) (E p)
    have hCoreBound := ZeroEstimates.Core.shift_finsetBoxSum (w.toBase5.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => layeredDigitSum (w.toBase5.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← hCoreBound, ← (w.toBase5.core P).pushforward_add, ZeroEstimates.box_add_finset_box_sum hfl _ hx hx']
    simp only [hSysAdd]
  · simp only [dif_neg h7, ZeroEstimates.finset_box_sum_zero6, MetricCone.box_zero]

end ZetaTheory.RealizationSystem.ResidueConeAdditivity
