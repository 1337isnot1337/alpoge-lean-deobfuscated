/- Reading edition
Uses rational approximation and equivariance hypotheses to obtain simultaneous fixed polar
witnesses with Busemann lower bounds, controlled norms, and prescribed center distance
bounds.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.N.NumberFieldBoxSumApproximation
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.AuxiliaryBounds.O.OrthogonalBlockApproximation
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.D.DisjointSupportPairingMonotonicity
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.AuxiliaryBounds.I.ImportedChainScaleConstants
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_fixed_polar_busemann_witnesses (hI : AdaptedPathDistanceIdentity w.toLocalExpansionData) {Γ Index11 : Type} [Fintype Γ] [Fintype Index11] (Θ : Place2 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (Place2 L))
    (evalMap8 : (SampleDomain → Γ) → w.W.M.F) (hEquivariant4 : Eqv evalMap8) (hVanish31 : ∀ X, Uniform2 X → InFixedPolar (evalMap8 X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε' ∧ norm2 (fixedProj y₀) ≤ δ)
    (hζ : ∀ X, Uniform2 X → norm2 (evalMap8 X) ≤ ζ)
    (t : Place2 L → (SampleDomain → Γ × Index11) → w.W.M.F) (ht : ∀ p, EquivariantPolarFamily (t p))
    (htp : ∀ p E, Uniform2 E → InAdaptedPathRange w.toLocalExpansionData (t p E))
    (r : (p : Place2 L) → (SampleDomain → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, Uniform2 G → InFixedPolar (r p G)) (γ ϱ : Place2 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      γ p ≤ (w.stageFactor p).b (evalMap8 X) ((w.stageFactor p).nu2 (t p (pair2 X Rx) ⊞₂ r p G)))
    (hGammaLe10 : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      norm2 (t p (pair2 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm2 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (variables : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index11)
    (hU : Uniform2 fun ω i => (variables i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (variables i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.LocalPointData)
    (hNuEq8 : ∀ p ∈ Ps, ν.n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun i => t p (pair2 (variables i) (auxVar2 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : Place2 L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, norm2 (fixedProj (y i)) ≤ δ) ∧
      dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => evalMap8 (variables i)) ≤ √N * ε' + N * δ ∧
      norm2 (coneSum Finset.univ fun i => evalMap8 (variables i)) ≤ √N * ζ ∧ (∀ p, InFixedPolar (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.stageFactor p).b (y i) ((w.stageFactor p).nu2 (x p))) ∧
      (∀ p ∈ Ps, norm2 (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.stageFactor p).nu2 (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.toLocalExpansionData.isDense
  obtain ⟨hUFirst, hUSecond⟩ := (nondegenerate_family_iff (E := fun i => pair2 (variables i) (auxVar2 i))).mp hU
  obtain ⟨y, hyR, hySpec, hyp, hyb, hyo⟩ := exists_orthogonal_approximants w evalMap8 hEquivariant4 hVanish31 hy₀ hN variables auxVar2 hU I hIn hId
  classical
  choose G J hJAux2 hGNondeg hLocality using fun p => exists_disjoint_uniform_copy (Θ p) (Finset.univ.biUnion I)
  have hDependsOn : ∀ p, DependsOn (G p) (J p : Set CoordSlot) := fun p => Locality.dependsOn_of_copySupport_is (hLocality p)
  have hJointDepends : DependsOn (fun ω i => (variables i ω, auxVar2 i ω)) ((Finset.univ.biUnion I : Finset CoordSlot) : Set CoordSlot) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have hIndepG : ∀ p, Indep (G p) fun ω i => (variables i ω, auxVar2 i ω) := fun p =>
    indep_of_disjoint_supports (hDependsOn p) hJointDepends (hJAux2 p).symm
  have hNondegPair : ∀ p i, Uniform2 (pair2 (pair2 (variables i) (auxVar2 i)) (G p)) := fun p i =>
    nondegenerate_pair_iff.mpr ⟨hUFirst i, hGNondeg p, ((hIndepG p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have hRhoNonneg : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (normOf_nonneg _) (hGammaLe10 p hp (variables i0) (auxVar2 i0) (G p) (hNondegPair p i0)).2
  have hZT : ∀ α, determinedBy (pair2 (variables α) (auxVar2 α)) (fun ω i => (variables i ω, auxVar2 i ω)) := fun α ω ω' h => congrFun h α
  have hPairFamilyIndepG : ∀ p, Indep (fun ω α => pair2 (variables α) (auxVar2 α) ω) (G p) := fun p => (hIndepG p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | Invariant2 (pair2 (variables α) (auxVar2 α)) u ∧ InFixedPolar u}
  have hK : ∀ α, IsBoxCone (K α) := fun α =>
    ⟨⟨ImportedChain.fixed_by_stabilizer_zero _, DigitPartitionGeometry.zero_inFixedPolar⟩, fun c u hu => ⟨TowerApproximation.fixed_smul hu.1 c,
      w.toLocalExpansionData.polar_weighted_box.2.2 c u hu.2⟩, fun u hu v hV => ⟨TowerApproximation.fixed_box hu.1 hV.1,
      w.toLocalExpansionData.polar_weighted_box.2.1 u v hu.2 hV.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, InFixedPolar u ∧ Invariant2 (pair2 (variables α) (auxVar2 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have hTPairMemK : ∀ p α, t p (pair2 (variables α) (auxVar2 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.perm_apply_eq_of_fixes_torsion (hUFirst α), (ht p).outputNode _ (hUFirst α)⟩
  have hImageMemK : ∀ α, evalMap8 (variables α) ∈ K α := fun α =>
    ⟨(hEquivariant4.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.mp (hUFirst α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      hVanish31 _ (nondegenerate_pair_iff.mp (hUFirst α)).1⟩
  have hBoxSumZero : coneSum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := DigitPartitions.finsetBoxSum_eq_zero fun _ _ => rfl
  have hRFixedByG : ∀ p, Invariant2 (G p) (r p (G p)) := fun p => (hr p).perm_apply_eq_of_fixes_torsion (hGNondeg p)
  have hRInFixedPolar : ∀ p, InFixedPolar (r p (G p)) := fun p => hr0 p (G p) (hGNondeg p)
  have hZeroFixedByG : ∀ p, Invariant2 (G p) (0 : w.W.M.F) := fun p => (stabilizer_fixed_closed_subcone _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have hZetaNonneg : 0 ≤ ζ := le_trans (normOf_nonneg _) (hζ _ (nondegenerate_pair_iff.mp (hUFirst i0)).1)
  have hb : norm2 (coneSum Finset.univ fun i => evalMap8 (variables i)) ≤ √N * ζ := by
    have h := (indep_sum_with_extra_factor hUSecond (FiniteProbability.indep_const_unit (Loc.stack hUSecond.1)) hK hKN (x := fun i => evalMap8 (variables i))
      (x' := fun _ => 0) hImageMemK h0K (y := 0) (y' := 0) (ImportedChain.fixed_by_stabilizer_zero _) (ImportedChain.fixed_by_stabilizer_zero _)).2.1
    simp only [hBoxSumZero, box_zero, dist_self] at h
    have hs : ∑ i, dist (evalMap8 (variables i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (normOf_nonneg _) (hζ _ (nondegenerate_pair_iff.mp (hUFirst i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : norm2 (coneSum Finset.univ fun i => evalMap8 (variables i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (coneSum Finset.univ fun i => t p (pair2 (variables i) (auxVar2 i))) ⊞₂ r p (G p), hRhoNonneg, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.toLocalExpansionData.polar_weighted_box.2.1 _ _ (indep_sum_with_extra_factor hUSecond (hPairFamilyIndepG p) hK hKN (x := fun i => t p (pair2 (variables i) (auxVar2 i)))
      (x' := fun _ => 0) (hTPairMemK p) h0K (hRFixedByG p) (hZeroFixedByG p)).1 (hRInFixedPolar p)
  · intro p hp i
    have hYMomentZero : (y i).mean2 = 0 := (hyR i).mean
    have hImageMomentZero : (evalMap8 (variables i)).mean2 = 0 := (hVanish31 _ (nondegenerate_pair_iff.mp (hUFirst i)).1).mean2
    have hBoxMomentZero : (t p (pair2 (variables i) (auxVar2 i)) ⊞₂ r p (G p)).mean2 = 0 :=
      (w.toLocalExpansionData.polar_weighted_box.2.1 _ _ (hTPairMemK p i).2 (hRInFixedPolar p)).mean2
    have hlip := abs_pairing_sub_le_dist_left (w.stageFactor p) hYMomentZero hImageMomentZero (((w.stageFactor p).center_properties
      (t p (pair2 (variables i) (auxVar2 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.stageFactor p).dist_center_origin, centered_of_first_moment_zero hBoxMomentZero] at hlip
    have hn := (hGammaLe10 p hp (variables i) (auxVar2 i) (G p) (hNondegPair p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (hySpec i)
    have hm : dist (y i) (evalMap8 (variables i)) * norm2 (t p (pair2 (variables i) (auxVar2 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (hySpec i) hn (normOf_nonneg _) hε
    have hg := hγ p hp (variables i) (auxVar2 i) (G p) (hNondegPair p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.stageFactor p).b (y i) ((w.stageFactor p).nu2 (t p (pair2 (variables i) (auxVar2 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, Invariant2 (restrictTo (I j)) (t p (pair2 (variables j) (auxVar2 j))) := fun j =>
      (hTPairMemK p j).1.mono (RenamingInvariance.pair_index_mutual_dependence (hIn j))
    have hρ : Invariant2 (restrictTo (J p)) (r p (G p)) := (hRFixedByG p).mono (RenamingInvariance.pair_index_mutual_dependence (hDependsOn p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((hJAux2 p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact b_single_le_folded_sum hI p hYMomentZero (fun j => t p (pair2 (variables j) (auxVar2 j))) I (fun j => htp p _ (hUFirst j)) huf
      (fun j => (hTPairMemK p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (hTPairMemK p j).2 (hTPairMemK p j).1) (J p) (r p (G p))
      hρ (hRInFixedPolar p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (indep_sum_with_extra_factor hUSecond (hPairFamilyIndepG p) hK hKN (x := fun i => t p (pair2 (variables i) (auxVar2 i))) (x' := fun _ => 0)
      (hTPairMemK p) h0K (hRFixedByG p) (hZeroFixedByG p)).2.1
    simp only [hBoxSumZero, box_zero] at hsum
    have hTDistSqLeRhoSq : ∀ i, dist (t p (pair2 (variables i) (auxVar2 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (pair2 (variables i) (auxVar2 i)) (G p) := (hIndepG p).symm.mono (hZT i) (fun ω ω' h => h)
      have hZeroInFixedPolar : InFixedPolar (0 : w.W.M.F) := DigitPartitionGeometry.zero_inFixedPolar
      have h2 := (indep_product_formulas (x := t p (pair2 (variables i) (auxVar2 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (hTPairMemK p i)).1 hZeroInFixedPolar (by rw [box_zero]; exact (hKN i _ (hTPairMemK p i)).1)
        (hTPairMemK p i).1 (stabilizer_fixed_closed_subcone _).1.zero (hRFixedByG p) (hZeroFixedByG p)).1
      simp only [box_zero] at h2
      have hn := (hGammaLe10 p hp (variables i) (auxVar2 i) (G p) (hNondegPair p i)).1
      have hn2 : dist (t p (pair2 (variables i) (auxVar2 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (normOf_nonneg _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have hRDistSqLeRhoSq : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (normOf_nonneg _) (hGammaLe10 p hp (variables i0) (auxVar2 i0) (G p) (hNondegPair p i0)).2 2
    have hs : ∑ i, dist (t p (pair2 (variables i) (auxVar2 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hTDistSqLeRhoSq i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm2 ((coneSum Finset.univ fun i => t p (pair2 (variables i) (auxVar2 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((coneSum Finset.univ fun i => t p (pair2 (variables i) (auxVar2 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (pair2 (variables i) (auxVar2 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := hRhoNonneg p hp; positivity) |>.2
  · intro p hp
    have hBoxSumBound := (indep_sum_with_extra_factor hUSecond (hPairFamilyIndepG p) hK hKN (x := fun i => t p (pair2 (variables i) (auxVar2 i))) (x' := fun _ => 0)
      (hTPairMemK p) h0K (hRFixedByG p) (hZeroFixedByG p)).1
    have hBoxSumFixedByPair : Invariant2 (fun ω i => (variables i ω, auxVar2 i ω)) (coneSum Finset.univ fun i => t p (pair2 (variables i) (auxVar2 i))) :=
      (stabilizer_fixed_closed_subcone _).1.coneSum fun i _ => (hTPairMemK p i).1.mono (hZT i)
    have hc := (dist_box_and_assoc_of_indep (hPairFamilyIndepG p) hBoxSumBound hBoxSumFixedByPair (hRFixedByG p) (hZeroFixedByG p)).1
    rw [box_zero] at hc
    rw [hNuEq8 p hp]
    refine le_trans ((w.stageFactor p).center_properties _ _).1 ?_
    rw [centered_of_first_moment_zero (w.toLocalExpansionData.polar_weighted_box.2.1 _ _ hBoxSumBound (hRInFixedPolar p)).mean2, centered_of_first_moment_zero hBoxSumBound.mean2, hc]
    exact (hGammaLe10 p hp (variables i0) (auxVar2 i0) (G p) (hNondegPair p i0)).2

end ZeroEstimates.Field.Quantitative2
