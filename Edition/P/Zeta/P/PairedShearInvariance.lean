/- Reading edition
Defines an invertible shear on paired residue families and shows it preserves cone box
sums and near-residue approximations, yielding good combined points for paired reductions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.C.CombinedPointDistanceAndGramTransfer
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.P.PairedGatheredPointApproximation
public import P.Zeta.P.PairResidueShear
public import P.Zeta.C.ConeSumShearInvariance
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing
public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.C.CombinedPointStabilityAndProfileMass
import P.ZeroEstimates.M.ModularShearApproximationBounds
import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.PairedShearInvariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

def shearPair2 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def shearPairFamily {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m :=
  fun j o => shearPair2 σ (fun j' => E j' o) j

theorem shearPair_neg_shearPair {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    shearPair2 (-σ) (shearPair2 σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [shearPair2, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [shearPair2, Sum.elim_inr]

def shearPairEquiv2 {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := shearPair2 σ
  invFun := shearPair2 (-σ)
  left_inv := shearPair_neg_shearPair σ
  right_inv e := by simpa using shearPair_neg_shearPair (-σ) e

def level_moduli_bounds {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance instNeZeroSumModulus {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (level_moduli_bounds q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def coordinateVectors {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, SampleDomain → ResidueVector D (q i)) (Y : ∀ i, SampleDomain → ResidueVector D (q' i)) :
    ∀ j, SampleDomain → ResidueVector D (level_moduli_bounds q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem boxSum_cone_shearPair (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, IsDecreasingProfile n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (coneSum Finset.univ fun j => w.toBase5.cone2 P n (A j) (shearPairFamily σ E j)) =
      coneSum Finset.univ fun j => w.toBase5.cone2 P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [Setup2.cone2, dif_neg h7]
  change w.toBase5.coneSum2 P n A (shearPairFamily σ E) = w.toBase5.coneSum2 P n A E
  rw [Setup2.coneSum_eq_shiftIncrement _ P h7, Setup2.coneSum_eq_shiftIncrement _ P h7]
  congr 1
  have hInlNeInr : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = rowShear2 (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, rowShear2, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, rowShear2, Function.update_apply, h', h]
    · simp [H, rowShear2, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (Uniform2 fun o j => H T j o) ∧
      Cone.coneSum2 (w.toBase5.sys P h7) n A (fun o j => H T j o) = Cone.coneSum2 (w.toBase5.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨ZeroEstimates.ConeBounds.nondegenerate_update_unimodular ih.1 (hInlNeInr p) (σ p.1), ?_⟩
      rw [← ih.2]
      have hForAllMeasures : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have hShiftLift2 := Cone.cone_update_eq (w.toBase5.sys P h7) hA (hInlNeInr p) (0 : Fin 2) hForAllMeasures 1 (σ p.1) ih.1
      rw [← hShiftLift2]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [rowShear2]
      · simp [rowShear2, Function.update_apply, hj]
  have hHEq : shearPairFamily σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, shearPairFamily, shearPair2]
  rw [hHEq]
  exact (key Finset.univ).2

theorem nearResidues_shearPair (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → SampleDomain → 𝓞 L} (hE : w.conjugatesNearResidues P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, prob (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.conjugatesNearResidues P n (δ + 2 * ε) (shearPairFamily (fun i => w.evalOrZero P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold ZeroEstimates.Field.Quantitative2.Setup2.conjugatesNearResidues at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : Uniform2 (fun o j => E j o) := by convert hU
    convert AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv      hU' (shearPairEquiv2 fun i => w.evalOrZero P n (s i)) <;> rfl
  · rcases α with i | i
    · have hFix : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | shearPairFamily (fun i => w.evalOrZero P n (s i)) E (Sum.inl i, τ') o ≠ w.evalOrZero P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.evalOrZero P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.evalOrZero P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, hEq⟩ := hn
        simp only [shearPairFamily, shearPair2, Sum.elim_inl]
        rw [e0, e1, hEq, smul_add, smul_mul', hFix, map_add, w.primePowerReduction_mul hP]
      calc prob (fun o => shearPairFamily (fun i => w.evalOrZero P n (s i)) E (Sum.inl i, τ') o ≠ w.evalOrZero P n (τ' • V' i o))
          ≤ pairConsistencyIndicator.real (({o | E (Sum.inl i, τ') o ≠ w.evalOrZero P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.evalOrZero P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have hShiftLift2 : ∀ o, shearPairFamily (fun i => w.evalOrZero P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [shearPairFamily, shearPair2, Sum.elim_inr]
      simp only [hShiftLift2]
      linarith

theorem nondegenerate_coordinate_vectors {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, SampleDomain → ResidueVector D (q i)} {Y : ∀ i, SampleDomain → ResidueVector D (q' i)}
    (h : Uniform2 (pair2 (fun o i => X i o) (fun o i => Y i o))) : Uniform2 fun o j => coordinateVectors X Y j o := by
  have h' := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv h
    (Equiv.sumPiEquivProdPi fun j => ResidueVector D (level_moduli_bounds q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem nondegenerate_coordinateVectors_apply {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, SampleDomain → ResidueVector D (q i)} {Y : ∀ i, SampleDomain → ResidueVector D (q' i)}
    (h : Uniform2 fun o j => coordinateVectors X Y j o) (j : ν ⊕ ν) : Uniform2 (coordinateVectors X Y j) :=
  AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := coordinateVectors X Y j) (E' := fun o (k : {k // k ≠ j}) => coordinateVectors X Y k o)
    (AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv h (Equiv.piSplitAt j _))

theorem isGoodCombinedPoint_pair_sums {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → GaloisWeightFamily L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (ha' : ∀ i, ShiftChainCondition w sc c B m (a' i)) (hq : ∀ i, IsAdmissibleExtension w sc m (q i))
    (hq' : ∀ i, IsAdmissibleExtension w sc m (q' i)) {X : ∀ i, SampleDomain → ResidueVector w.D (q i)} {Y : ∀ i, SampleDomain → ResidueVector w.D (q' i)}
    (hXY : Uniform2 (pair2 (fun o i => X i o) (fun o i => Y i o))) :
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.galoisIntegerLift 1 (X i)) fun i => w.galoisIntegerLift 1 (Y i))
      ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i)) := by
  classical
  have hU := nondegenerate_coordinate_vectors hXY
  have hNondegSum : ∀ j, Uniform2 (coordinateVectors X Y j) := nondegenerate_coordinateVectors_apply hU
  have haS : ∀ j, ShiftChainCondition w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have hDepthBound : ∀ j, IsAdmissibleExtension w sc m (level_moduli_bounds q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.hApproximation8 (ν := ν ⊕ ν) m (Sum.elim a a') (level_moduli_bounds q q') (coordinateVectors X Y) (fun _ => 1) hT haS hDepthBound hNondegSum
    (fun _ => le_rfl)
  have hWeightEq : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have hElimEq : (fun j => w.galoisIntegerLift 1 (coordinateVectors X Y j)) = Sum.elim (fun i => w.galoisIntegerLift 1 (X i)) fun i => w.galoisIntegerLift 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have hSumEq : (coneSum Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.evalOrZero (Sum.elim a a' j) (level_moduli_bounds q q' j) (coordinateVectors X Y j)) =
      (coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact ZetaTheory.RealizationSystem.finset_box_sum_sum_type_of_flat hU _ (fun j => R.outputNode _ (haS j) (hDepthBound j) (hNondegSum j))
      (fun j => R.fix _ (haS j) (hDepthBound j) (hNondegSum j))
  rw [hWeightEq, hElimEq, hSumEq] at h
  exact h

theorem dist_box_sums_signed_shift_le {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → GaloisWeightFamily L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (ha' : ∀ i, ShiftChainCondition w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, IsAdmissibleExtension w sc m (q i)) (hq' : ∀ i, IsAdmissibleExtension w sc m (q' i))
    (hq'' : ∀ i, IsAdmissibleExtension w sc m (q'' i)) {X : ∀ i, SampleDomain → ResidueVector w.D (q i)} {Y : ∀ i, SampleDomain → ResidueVector w.D (q' i)}
    {X' : ∀ i, SampleDomain → ResidueVector w.D (q'' i)} (hXY : Uniform2 (pair2 (fun o i => X i o) (fun o i => Y i o)))
    (hXPrimeYNondeg : Uniform2 (pair2 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, prob (fun o => w.galoisIntegerLift 1 (X' i) o ≠ w.galoisIntegerLift 1 (X i) o + s i * w.galoisIntegerLift 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q'' i) (X' i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i))
      ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with hEmpty | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, coneSum Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold coneSum
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.tPowInvPos) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, hg, -, -⟩ := ha i₀
  have hDepthN : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  have hx := isGoodCombinedPoint_pair_sums R hν ha ha' hq'' hq' hXPrimeYNondeg
  have hx' := isGoodCombinedPoint_pair_sums R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, hInvBetaLeTau⟩, -, -, hTPowLeBeta, hBetaLeLo, -⟩, -, hThin, hcLarge⟩ := hg
  have hSupported : w.Support2 sc.ω := ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.supported4 w hThin
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hCardLeDim : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeDim : 1 ≤ w.supportedSet := hOneLeCardD.trans hCardLeDim
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hDimLeT : w.supportedSet ≤ sc.T := (le_self_pow₀ hOneLeDim (by norm_num : (10 : ℕ) ≠ 0)).trans hcLarge
  have h32 : 32 * w.supportedSet ≤ sc.T := by
    rcases le_or_gt w.supportedSet 2 with h2 | h2
    · linarith
    · have hPowNine : (2 : ℝ) ^ 9 ≤ w.supportedSet ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have hPowTen : w.supportedSet ^ 10 = w.supportedSet * w.supportedSet ^ 9 := by ring
      nlinarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ hOneLeT hc0).trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hOneLeBetaT hc0).trans hBetaLeLo
  have hOneLeLo : 1 ≤ sc.lo := hOneLeBetaT.trans hlo
  have hτ : 0 < sc.τ := sc.tauPos
  have hOneLeTauMulBeta : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hInvBetaLeTau hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hCardLe : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.supportedSet) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have hDimLeScaled : w.supportedSet ≤ sc.τ * g.β * w.supportedSet := le_mul_of_one_le_left (by linarith) hOneLeTauMulBeta
    linarith
  have hUnitLoc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hEntropyLe : H (fun _ : SampleDomain => ()) ≤ (InfiniteDepthScaling.depth sc m).T ^ 2 := by
    have : H (fun _ : SampleDomain => ()) = 0 := by simp [H, prob]
    rw [this]
    positivity
  have key := dist_combined_le_of_cone_dist (sd := InfiniteDepthScaling.depth sc m) hDimLeT hSupported hx hx' hUnitLoc hUnitLoc hEntropyLe hEntropyLe
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [MetricCone.zero_smul2, MetricCone.box_zero] at key
    calc _ ≤ 0 + (InfiniteDepthScaling.depth sc m).e * (InfiniteDepthScaling.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.SubFamily := hSupported hP
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hYNonneg : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans hPLeY
  have hPowLe : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY m
  have hYPowNonneg : 0 ≤ sc.Y ^ m := pow_nonneg hYNonneg m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with hQDef
  have hLeCeil : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have hQLe : ∀ j, Q ≤ level_moduli_bounds q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have hPowLeYMulLo : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := hPowLe.trans (le_mul_of_one_le_right hYPowNonneg hOneLeLo)
  have hPQ : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ Q := by
    rw [hDepthN]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact hPowLeYMulLo.trans hLeCeil
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have hQPos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ hQPos, hDepthN]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left hPowLe (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right hCardLe hYPowNonneg
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left hLeCeil (by positivity)
  obtain ⟨E', hE2⟩ := w.exists_conjugates_near_residues hSp (InfiniteDepthScaling.depth sc m).n (ν := ν ⊕ ν) (q := level_moduli_bounds q q') Q hPQ hQLe
    (coordinateVectors X Y) (nondegenerate_coordinate_vectors hXY)
  have hElimEq : (fun j => w.galoisIntegerLift 1 (coordinateVectors X Y j)) = Sum.elim (fun i => w.galoisIntegerLift 1 (X i)) fun i => w.galoisIntegerLift 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [hElimEq] at hE2
  have hE := nearResidues_shearPair w hSp hE2 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [hDepthN]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨shearPairFamily (fun i => w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hE2.1, fun α τ => (hE2.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := boxSum_cone_shearPair w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert hE2.1) (fun i => w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end ZetaTheory.RealizationSystem.PairedShearInvariance
