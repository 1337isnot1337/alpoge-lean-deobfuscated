/- Reading edition
Shows nondegeneracy survives adding a trivial Unit index, bounds the Gram pairing of a
cone below by its negative mass, and bounds reduced distances to signed expansions for
most good primes.
-/

module
public import P.AuxiliaryBounds.V.VanishingWeightsGramEstimates
public import P.AuxiliaryBounds.C.ConeMassDigitDecomposition
public import P.AuxiliaryBounds.C.ConeStabilizerFixedSums
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem nondegenerate_const_unit {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) : Uniform2 (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have hUnitEventEq : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [hUnitEventEq, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem Setup2.neg_mass_le_gram_cone (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (B : SignedDigitExpansion) :
    -ZeroEstimates.Cone.mass2 P n a ≤ pairing2 (w.cone2 P n a E) (B.neg2 (w.A.res P)) := by
  unfold Setup2.cone2
  rw [dif_pos hP]
  have hneg : B.neg2 (w.A.res P) = (w.core P).shiftIncrement (B.neg2 (w.core P).W') := by
    unfold SignedDigitExpansion.neg2
    rw [(w.core P).shift_increment_renaming_smul2, shift_increment_index_element2 (w.core P)]
  rw [hneg, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
  have h := ZeroEstimates.Cone.neg_mass_sum_le_gram_cone (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (nondegenerate_const_unit hE) B
  simpa [ZeroEstimates.Cone.coneSum2, coneSum] using h

theorem Setup2.VanishingWeights.dist_restrict_le_forMostGoodPrimes {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) (B : SignedDigitExpansion) :
    sc.ω.ForMostGoodPrimes sc.e fun P => dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (B.neg2 w.A.toEquivariantModel)) ≤
      sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a) := by
  have hN : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.exists_nondeg_mod_approx w hX hP
  have h1 := hQ E hE
  have hReduceNeg : w.A.restrictValue P (B.neg2 w.A.toEquivariantModel) = B.neg2 (w.A.res P) := by
    unfold SignedDigitExpansion.neg2
    rw [reduce_smul_action, reduce_indexElement]
  have hnB : norm2 (B.neg2 (w.A.res P)) = norm2 (B.neg2 w.A.toEquivariantModel) := by
    rw [← hReduceNeg]; exact ArithmeticModel.norm_reduce P _
  rw [hReduceNeg]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hpos := w.neg_mass_le_gram_cone P h7 J.toBoundedStep hE.exists_uniform_multiplier_of_lifts B
  have hConeMassEq : ZeroEstimates.Cone.mass2 P sc.n a = totalWeight5 sc.n a :=
    cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P J.toBoundedStep.1 J.supp (sc.bounded2 P hP).1
  rw [hConeMassEq] at hpos
  have hnc : norm2 (w.cone2 P sc.n a E) ≤ norm2 (J.Y X) + sc.e := by
    have hConeDistTri := dist_triangle (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) 0
    have hDistReducedYLe : dist (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm2 (w.cone2 P sc.n a E) = dist (w.cone2 P sc.n a E) 0 := rfl
    have hr0 : norm2 (w.A.restrictValue P (J.Y X)) = dist (w.A.restrictValue P (J.Y X)) 0 := rfl
    have hr : norm2 (w.A.restrictValue P (J.Y X)) = norm2 (J.Y X) := ArithmeticModel.norm_reduce P _
    linarith
  have hdc : dist (w.cone2 P sc.n a E) (B.neg2 (w.A.res P)) ≤
      √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner, hnB]
    have h0 := normOf_nonneg (w.cone2 P sc.n a E)
    nlinarith
  calc dist (w.A.restrictValue P (J.Y X)) (B.neg2 (w.A.res P))
      ≤ dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) + dist (w.cone2 P sc.n a E) (B.neg2 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a) :=
        add_le_add h1 hdc

end ZeroEstimates
