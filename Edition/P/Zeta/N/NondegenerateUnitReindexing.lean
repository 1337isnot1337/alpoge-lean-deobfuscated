/- Reading edition
Shows uniformity of random coordinate tuples is preserved when adding or removing a Unit index, for one family and for a pair. It then assembles a cone evaluation approximation. The prime is at least 7 and exceeds r, the band profile is admissible, delta lies between 0 and 1, shifted monomial rows approximate the saturated evaluation, and a norm bound holds for every uniform family. The distance bound carries the factor 100 * (r + 1). Warning: the `nondegenerate` theorem names conclude `Uniform2` uniformity. Warning: `hkLe4` is the saturated evaluation function, not an inequality.
-/

module
public import P.Zeta.T.TangentConeDistanceBound
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.WindowAuxLemmas
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Full2

theorem nondegenerate_unit_drop2 {m N : ℕ} [NeZero N] {E : SampleDomain → Unit × Fin (m + 1) → ZMod N} (hE : Uniform2 E) :
    Uniform2 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := Locality.nondegenerate_comp_equiv hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem nondegenerate_unit_lift {m N : ℕ} [NeZero N] {E : SampleDomain → Fin (m + 1) → ZMod N} (hE : Uniform2 E) :
    Uniform2 fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := Locality.nondegenerate_comp_equiv hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem nondegenerate_pair_unit_lift {m N : ℕ} [NeZero N] {E E' : SampleDomain → Fin (m + 1) → ZMod N} (hE : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := Locality.nondegenerate_comp_equiv hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [pair2, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem cone_eval_approx_family_assembly {w : ZeroEstimates.Setup2} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : ExtendedGridPoint)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (hRLtP : r < (P : ℕ)) (hSaturated : IsSaturated2.AdmissibleBandProfile (P : ℕ) n ϖ (gridWeightSum g f))
    {δ : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hApproxLeAll : ∀ k ≤ r, ApproxLe δ (conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P)
      (hkLe4 n ϖ r 0 g f P))
    (h0 : ∀ E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), Uniform2 E → norm2 (fixedProj (hkLe4 (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    dist (hkLe4 n ϖ r 0 g f P E) (conePrimeEval (w := w) n (IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with hEMap
  have hUniform : Uniform2 E' := nondegenerate_unit_drop2 hE
  have hConeBound : ∀ k ≤ r, ApproxLe δ (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))))
      (IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ r 0 (gridWeightSum g f)) := by
    intro k hk E₁ E₂ h12
    have h := hApproxLeAll k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (nondegenerate_pair_unit_lift h12)
    simp only [conePrimeEval, hkLe4, dif_pos h7] at h
    exact h
  have hUniformAll : ∀ F : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n), Uniform2 F →
      norm2 (fixedProj (IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ r 0 (gridWeightSum g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (nondegenerate_unit_lift hF)
    simp only [hkLe4, dif_pos h7] at h
    exact h
  have hres := ZetaTheory.Full2.SaturationEstimates.dist_tangentCone_le_sqrt (w.sys P h7) w.uniform_zilber_pink_of_reduction h7 hr hRLtP hn hϖ hSaturated hDeltaNonneg hδ1 hConeBound hUniformAll hUniform
  have hF : norm2 (partitionValue (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [normFromZero_partitionElement_sq hUniform.1, hUniform.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : norm2 (partitionValue (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (normOf_nonneg _)]
  simp only [hkLe4, conePrimeEval, dif_pos h7]
  rw [hF'] at hres
  exact hres

end ZetaTheory.Full2.WindowAuxLemmas
