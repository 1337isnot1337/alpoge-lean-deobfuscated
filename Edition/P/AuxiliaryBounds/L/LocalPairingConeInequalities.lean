/- Reading edition
Proves inequalities for the local pairing on the cone. These cover invariance under
fiber-fixing renamings, nonnegative Gram values, monotonicity under stabilizer projection
and ordered sums, and a √N-averaged bound for shifted coordinates.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.L.LocalPairingStabilizerProjection
public import P.AuxiliaryBounds.S.ShiftedFamilyPairingEstimate

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem localPairing_smul_eq_of_fixes_fiber {g : RenamingGroup} (hg : ∀ s', g • η.eval2 s' = η.eval2 s') (z : W.M.F) :
    ProjectiveFiltration.localPairing s (g • z) η = ProjectiveFiltration.localPairing s z η :=
  localPairing_smul_invariant η s hg z

theorem gram_constantLift_nonneg2 {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : SampleDomain → Δ} (hT : Loc T) (hη : ∀ s', Invariant2 T (η.eval2 s'))
    {R : (SampleDomain → Γ) → W.M.F} (hR : EquivariantPolarFamily R) (hRadiusLe11 : Le R R) {E : SampleDomain → Γ} (hE : Uniform2 E) :
    0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (R E)) η := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun x : PrimeFieldClosure p => (x : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  refine ge_of_tendsto (ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [ProjectiveFiltration.genericFiber_constantLift]
  exact gram_nonneg_of_le_self hR hRadiusLe11 hE ((hη s').fixed_by_finite_coord_stabilizer hT)

theorem localPairing_le_stabilizerProj2 {Δ : Type} {T : SampleDomain → Δ} (hT : Loc T) (hη : ∀ s', Invariant2 T (η.eval2 s')) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) :
    ProjectiveFiltration.localPairing s u η ≤ ProjectiveFiltration.localPairing s (stabilizerProj T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have hDependsPair : DependsOn (pair2 T (restrictTo I₂)) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) := by
    intro x y hxy
    show (T x, restrictTo I₂ x) = (T y, restrictTo I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have hFixedUnion : SupportedOn (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).supported_on_of_depends_on hDependsPair
  have hDependsUnion : DependsOn T ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact localPairing_le_stabilizerProj η s hDependsUnion hFixedUnion fun g hg => localPairing_smul_eq_of_fixes_fiber η s (fun s' => hη s' g hg) u

theorem localPairing_add_le_of_le {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : SampleDomain → Δ} (hT : Loc T) (hη : ∀ s', Invariant2 T (η.eval2 s'))
    {L : SampleDomain → Γ} {Y : SampleDomain → Θ} (hL : Uniform2 L) (hIndep70 : Indep L Y) (hLDetermined : determinedBy L T) (hYDet : determinedBy Y T)
    {x R : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (hR : EquivariantPolarFamily R) (hxR : EquivariantPolarFamily fun E => x E ⊞₂ R E) (hle : Le x R)
    (hRadiusLe11 : Le R R) {z' : W.M.F} (hz' : InFixedPolar z') (hFixed50 : Invariant2 Y z') :
    ProjectiveFiltration.localPairing s (x L ⊞₂ z') η ≤ ProjectiveFiltration.localPairing s (R L ⊞₂ z') η := by
  have hfix : ∀ {targetType : Type} {Z : SampleDomain → targetType} {u v : W.M.F}, Invariant2 Z u → Invariant2 Z v → Invariant2 Z (u ⊞₂ v) :=
    fun hu hMem => (stabilizer_fixed_closed_subcone _).1.box _ hu _ hMem
  obtain ⟨A, hA, hLeT⟩ := exists_nondegenerate_indep Γ hT
  have hDetermined : determinedBy (pair2 L Y) T := fun ω ω' h => Prod.ext (hLDetermined ω ω' h) (hYDet ω ω' h)
  have hIndepAL : Indep A L := hLeT.mono (fun _ _ h => h) hLDetermined
  have hIndepPair : Indep (pair2 A L) Y := ((hLeT.mono (fun _ _ h => h) hDetermined).box_assoc2 hIndep70).1
  have hNondegenerate : Uniform2 (pair2 (fun ω => L ω + -A ω) A) := (nondegenerate_pair_iff.2 ⟨hL, hA, hIndepAL.symm⟩).pair_add_comp_left fun a => -a
  have hNondegDiff : Uniform2 (fun ω => L ω + -A ω) := hNondegenerate.of_pair_left
  have hV : ∀ {u : W.M.F}, Invariant2 A u → Invariant2 (pair2 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hFixedPair : ∀ {u : W.M.F}, Invariant2 L u → Invariant2 (pair2 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have hFixedDiff : ∀ {u : W.M.F}, Invariant2 (fun ω => L ω + -A ω) u → Invariant2 (pair2 A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have hFixedOfDet : ∀ {targetType : Type} {Z : SampleDomain → targetType} {u : W.M.F}, determinedBy Z T → Invariant2 Z u → Invariant2 T u := fun hDet h => h.mono hDet
  have hPermEq := hR.eqv.perm_apply_eq_of_fixes_torsion hNondegDiff
  have hOutA := hR.outputNode _ hNondegDiff
  have hOutL := hR.outputNode _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) hNondegenerate.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := hRadiusLe11 (fun ω => L ω + -A ω) A hNondegenerate
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := ProjectiveFiltration.local_pairing_add_limit_le η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := gram_constantLift_nonneg2 η hT hη hR hRadiusLe11 hNondegDiff
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [box_comm (x L) z', ← (dist_box_and_assoc_of_indep hIndepPair.symm hz' hFixed50 (hFixedPair (hx.eqv.perm_apply_eq_of_fixes_torsion hL)) (hFixedDiff hPermEq)).2, e1]
  have s2 := ProjectiveFiltration.local_pairing_add_limit_le η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := gram_constantLift_nonneg2 η hT hη hR hRadiusLe11 hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (dist_box_and_assoc_of_indep hIndepPair.symm hz' hFixed50 (hfix (hV (hx.eqv.perm_apply_eq_of_fixes_torsion hA)) (hFixedDiff hPermEq)) (hV (hR.eqv.perm_apply_eq_of_fixes_torsion hA))).2,
      box_comm (x A), ← (dist_box_and_assoc_of_indep hNondegenerate.linear_independent_of_cover hOutA hPermEq (hx.eqv.perm_apply_eq_of_fixes_torsion hA) (hR.eqv.perm_apply_eq_of_fixes_torsion hA)).2,
      box_comm (x A) (R A), (dist_box_and_assoc_of_indep hNondegenerate.linear_independent_of_cover hOutA hPermEq (hR.eqv.perm_apply_eq_of_fixes_torsion hA) (hx.eqv.perm_apply_eq_of_fixes_torsion hA)).2, ← e2,
      ← (dist_box_and_assoc_of_indep hIndepAL.symm hOutL (hR.eqv.perm_apply_eq_of_fixes_torsion hL) (hR.eqv.perm_apply_eq_of_fixes_torsion hA) (hx.eqv.perm_apply_eq_of_fixes_torsion hA)).2,
      (dist_box_and_assoc_of_indep hIndepPair.symm hz' hFixed50 (hFixedPair (hR.eqv.perm_apply_eq_of_fixes_torsion hL)) (hV (hfix (hR.eqv.perm_apply_eq_of_fixes_torsion hA) (hx.eqv.perm_apply_eq_of_fixes_torsion hA)))).2,
      box_comm (z' ⊞₂ R L), box_comm (R A) (x A)]
  have hu : Invariant2 T (z' ⊞₂ R L) := hfix (hFixedOfDet hYDet hFixed50) (hFixedOfDet hLDetermined (hR.eqv.perm_apply_eq_of_fixes_torsion hL))
  have hLocPair : Loc (pair2 A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, Invariant2 A u → Invariant2 (pair2 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, Invariant2 T u → Invariant2 (pair2 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have hFixed : FixedByFiniteCoordStabilizer ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.perm_apply_eq_of_fixes_torsion hA)) (hsnd hu)).fixed_by_finite_coord_stabilizer hLocPair
  have hBound := localPairing_le_stabilizerProj2 η s hT hη hFixed
  rw [proj_box_eq_of_indep hLeT (fun _ _ h => h) (hxR.outputNode A hA) (hxR.eqv.perm_apply_eq_of_fixes_torsion hA) hu,
    (show stabilizerProj T (z' ⊞₂ R L) = z' ⊞₂ R L from proj_eq_self ((stabilizer_fixed_closed_subcone T).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone T).2) hu)] at hBound
  rw [r1] at s1
  rw [r2] at s2
  rw [box_comm (R L) z']
  linarith

theorem localPairing_shift_average_bound {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : SampleDomain → Γ'} {Y : SampleDomain → Γ}
    {familySeq : SampleDomain → Fin N → Γ} (hYW : Uniform2 (pair2 Y familySeq)) (hLIndepPair : Indep L (pair2 Y familySeq)) {z : W.M.F} (hz : InFixedPolar z)
    (hZFixed2 : Invariant2 L z) {e : (SampleDomain → Γ) → W.M.F} (he : EquivariantPolarFamily e) (c : ℝ≥0) (σ : Fin N → RenamingGroup)
    (hRenameL : ∀ j, rename2 (σ j) L = L) (hRenameLPrime : ∀ j, rename2 (σ j) Y = fun ω => Y ω + familySeq ω j)
    (hSigmaFixesFiber : ∀ j s', σ j • η.eval2 s' = η.eval2 s') :
    ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η - c * pairing2 (partitionValue W Y) (e Y) - norm2 (e Y) * dist η (ProjectiveFiltration.constantLift _ (c • partitionValue W familySeq)) / √(N : ℝ) ≤
      ProjectiveFiltration.localPairing s z η :=
  localPairing_sub_le_of_symmetric_shifts η s hN hYW hLIndepPair hz hZFixed2 he c σ hRenameL hRenameLPrime hSigmaFixesFiber

end ZeroEstimates.Cone
