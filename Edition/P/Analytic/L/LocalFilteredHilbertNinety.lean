/- Reading edition
Proves a filtered Hilbert 90 statement for the completed tensor algebra in a cyclic
extension, where deep units of norm one have the form w over σ(w) with w in the same
filtration level.
-/

import Mathlib
import P.Analytic.G.GeometricSeriesInverseInLocalFiltration
import P.Analytic.A.AdicCauchyLimitsInLocalShifts
import P.Analytic.F.FiltrationTateCohomologyVanishing
import P.Analytic.T.TraceApproximationLocalFiltration
import P.Analytic.S.SigmaDifferenceApproximation
import P.Analytic.L.LocalNormLinearization
import P.Analytic.T.TensorNormCyclicProduct

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem filtered_hilbert90_local_tensor (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j →
      act2 K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j ∧
          norm2 K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j →
      norm2 K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ galoisOrbitLattice K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * act2 K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ galoisOrbitLattice K M v α k → w - 1 ∈ galoisOrbitLattice K M v α j →
      z * w ∈ galoisOrbitLattice K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (localShiftPoint_antitone α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, hVal⟩ : ∃ f : Additive (latticeUnitSubgroup K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : latticeUnitSubgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [hVal, hVal] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have hValAdd : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [hVal, hVal, hVal]; rfl
  have hValZero : val 0 = 1 := by rw [hVal]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← hValAdd, neg_add_cancel, hValZero]
  have hValSubOneMem : ∀ x, val x - 1 ∈ galoisOrbitLattice K M v α j := by
    intro x; rw [hVal]; exact (mem_periodGraphPlane_iff_sub_one_mem α hα c hmul j hj _).1 (Additive.toMul x).2
  have hExistsValOfSubOneMem : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ galoisOrbitLattice K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using isUnit_one_add_of_mem α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (mem_periodGraphPlane_iff_sub_one_mem α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [hVal]; exact IsUnit.unit_spec hu
  choose T hT using fun x => hExistsValOfSubOneMem (act2 K M (v.adicCompletion K) σ (val x)) (by
    rw [show act2 K M (v.adicCompletion K) σ (val x) - 1 = act2 K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact localShiftPoint_galois_stable α σ j _ (hValSubOneMem x))
  let S : AddMonoid.End (Additive (latticeUnitSubgroup K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, hValZero, map_one])
      map_add' := fun x y => hinj (by rw [hT, hValAdd, hValAdd, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = act2 K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = act2 K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, arithmetic_action_one2]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', arithmetic_action_mul2, ← ih, ← hS]
      rfl
  have hValGeomSum : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, act2 K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact hValZero
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← hValAdd]
      rfl
  have hN : ∀ x, val (CyclicCohomology.normSumEnd S (orderOf σ) x) = norm2 K M (v.adicCompletion K) (val x) := by
    intro x
    rw [normFromZero_eq_prod_pow_generator σ hσ, ← hValGeomSum]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = act2 K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨subgroups, hSubgroupMem⟩ : ∃ subgroups : ℕ → AddSubgroup (Additive (latticeUnitSubgroup K M v α j)),
      ∀ r x, x ∈ subgroups r ↔ val x - 1 ∈ galoisOrbitLattice K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ galoisOrbitLattice K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ galoisOrbitLattice K M v α (j + r) := ha
          have hb' : val b - 1 ∈ galoisOrbitLattice K M v α (j + r) := hb
          show val (a + b) - 1 ∈ galoisOrbitLattice K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [hValAdd]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (hValSubOneMem b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ galoisOrbitLattice K M v α (j + r)
          rw [hValZero, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ galoisOrbitLattice K M v α (j + r) := ha
          show val (-a) - 1 ∈ galoisOrbitLattice K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (hValSubOneMem (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have hSPowOrderEqOne : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, arithmetic_action_one2]
    rfl
  have hanti : ∀ r, subgroups (r + 1) ≤ subgroups r := by
    intro r x hx
    rw [hSubgroupMem] at hx ⊢
    exact localShiftPoint_antitone α (by push_cast; omega) hx
  have htop : subgroups 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [hSubgroupMem]; simpa using hValSubOneMem x
  have hSMem : ∀ r x, x ∈ subgroups r → S x ∈ subgroups r := by
    intro r x hx
    rw [hSubgroupMem] at hx ⊢
    rw [hS1]; exact localShiftPoint_galois_stable α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ subgroups r) → x = 0 := by
    intro x hx
    apply hinj
    rw [hValZero]
    refine sub_eq_zero.1 (eq_zero_of_mem_all_localShiftPoint α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (hSubgroupMem 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact localShiftPoint_antitone α hk this
    · have := (hSubgroupMem (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (latticeUnitSubgroup K M v α j), (∀ r, y r ∈ subgroups r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ subgroups r := by
    intro y hy
    obtain ⟨s, hs⟩ := shift_cauchy_converges α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, hValAdd]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((hSubgroupMem r _).1 (hy r)) (hValSubOneMem _))
    have hs0 : s - 1 ∈ galoisOrbitLattice K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, hValZero] using this
    obtain ⟨preimage, hsx⟩ := hExistsValOfSubOneMem s hs0
    refine ⟨preimage, fun r => ?_⟩
    rw [hSubgroupMem, sub_eq_add_neg preimage, hValAdd, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (hValSubOneMem _)
  have hOneSubApply : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have hSubgroupStep : ∀ r x, x ∈ subgroups r → S x - x ∈ subgroups (r + 1) →
      ∃ y ∈ subgroups r, x - CyclicCohomology.normSumEnd S (orderOf σ) y ∈ subgroups (r + 1) := by
    intro r x hx hSubMemNext2
    rw [hSubgroupMem] at hx hSubMemNext2
    rw [hcast] at hSubMemNext2
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : act2 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ galoisOrbitLattice K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), hValAdd, hS] at hSubMemNext2
      have h1 : act2 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (act2 K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(act2 K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ hSubMemNext2 (hValSubOneMem x)
    obtain ⟨b, hb, hab⟩ := exists_trace_approx_of_sigma_fixed_mod α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ galoisOrbitLattice K M v α j := localShiftPoint_antitone α (by omega) hb
    obtain ⟨y, hy⟩ := hExistsValOfSubOneMem (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hSubgroupMem, hy]; simpa using hb
    · rw [hSubgroupMem, hcast, sub_eq_add_neg x, hValAdd]
      have hq' := hneg (CyclicCohomology.normSumEnd S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := norm_one_add_sub_trace_mem α c hmul (j + r) hi b hb
      have h1 : val x * val (-CyclicCohomology.normSumEnd S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ b) -
            (norm2 K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ b))) *
            val (-CyclicCohomology.normSumEnd S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (hValSubOneMem _)
  have g1 : ∀ r x, x ∈ subgroups r → CyclicCohomology.normSumEnd S (orderOf σ) x ∈ subgroups (r + 1) →
      ∃ y ∈ subgroups r, x - (y - S y) ∈ subgroups (r + 1) := by
    intro r x hx hSubMemNext
    rw [hSubgroupMem] at hx hSubMemNext
    rw [hcast, hN] at hSubMemNext
    have hi : (c : ℤ) < j + r := by omega
    have hc := norm_one_add_sub_trace_mem α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have hActionSumMemNext : ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ (val x - 1) ∈ galoisOrbitLattice K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ (val x - 1) = (norm2 K M (v.adicCompletion K) (val x) - 1) -
          (norm2 K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem hSubMemNext hc
    obtain ⟨b, hb, hab⟩ := exists_sigma_difference_approx_of_trace_mod α hα σ hσ (j + r) (val x - 1) hx hActionSumMemNext
    have hbj : b ∈ galoisOrbitLattice K M v α j := localShiftPoint_antitone α (by omega) hb
    obtain ⟨y, hy⟩ := hExistsValOfSubOneMem (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hSubgroupMem, hy]; simpa using hb
    · rw [hSubgroupMem, hcast, show x - (y - S y) = x + S y + -y by abel, hValAdd, hValAdd, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have hActionBMem : act2 K M (v.adicCompletion K) σ b ∈ galoisOrbitLattice K M v α (j + r) := localShiftPoint_galois_stable α σ _ _ hb
      have hMulActionBMemNext : (val x - 1) * act2 K M (v.adicCompletion K) σ b ∈ galoisOrbitLattice K M v α (j + r + 1) :=
        localShiftPoint_antitone α (by omega) (hmul _ _ _ _ hx hActionBMem)
      have h1 : val x * act2 K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - act2 K M (v.adicCompletion K) σ b)) + (val x - 1) * act2 K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab hMulActionBMemNext) (hValSubOneMem _)
  have hH := trivial_tate_cohomology_of_filtration S (orderOf σ) hSPowOrderEqOne subgroups hanti htop hSMem hsep hcomp hSubgroupStep g1
  have hFixedHasNormPreimage : ∀ x, S x = x → ∃ y, CyclicCohomology.normSumEnd S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [hOneSubApply, hx, sub_self]
    have hsub : Subsingleton (CyclicCohomology.FixedPointsModNorm S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (CyclicCohomology.normSumEnd S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have hNormZeroIsDifference : ∀ x, CyclicCohomology.normSumEnd S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (CyclicCohomology.normSumEnd S (orderOf σ)).ker := by
      show CyclicCohomology.normSumEnd S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (CyclicCohomology.oddTateCohomology S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (CyclicCohomology.normSumEnd S (orderOf σ)).ker) :
        (CyclicCohomology.normSumEnd S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (CyclicCohomology.normSumEnd S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← hOneSubApply]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu hNormZero => ?_⟩
  · obtain ⟨x, hx⟩ := hExistsValOfSubOneMem u hu
    obtain ⟨y, hy⟩ := hFixedHasNormPreimage x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : latticeUnitSubgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hVal]; exact hValSubOneMem y, ?_⟩
    rw [← hVal, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := hExistsValOfSubOneMem u hu
    obtain ⟨y, hy⟩ := hNormZeroIsDifference x (hinj (by rw [hN, hx, hValZero]; exact hNormZero))
    refine ⟨((Additive.toMul y : latticeUnitSubgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hVal]; exact hValSubOneMem y, ?_⟩
    rw [← hVal, ← hx, ← hS, ← hValAdd, ← hy, sub_add_cancel]


end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
