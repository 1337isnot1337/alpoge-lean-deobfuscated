/- Reading edition
Proves iterated midpoints stay in tangent-realized sets of complete CAT(0) spaces, a
Pythagorean identity for disjointly supported blocks, and existence of mutually orthogonal
rational approximants to independent random samples.
-/

module

public import P.AuxiliaryBounds.A.AdaptedPathMassDefect
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.D.DisjointInvolutiveSwapsExistence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

theorem foldr_midpoint_mem_of_tangentRealization {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X} (hK : IsBoxCone K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem dist_sq_foldr_disjoint_blocks {A : ArithmeticModel} {σ : Type} [DecidableEq σ] (L : σ → Finset CoordSlot) (y b : σ → A.M.F)
    (hy : ∀ k, SupportedOn (L k) (y k)) (hb : ∀ k, SupportedOn (L k) (b k)) (hy0 : ∀ k, (y k).mean2 = 0)
    (hNonneg6 : ∀ k, (b k).mean2 = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, SupportedOn (L k) (u k)) →
        (SignedDigitExpansion.copySupport (L j)).IsAdapted A.toEquivariantModel ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show StepsDisjointGenerated _ (L j) ((1 : RenamingGroup)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact SupportedOn.agreeOff (foldr_midpoint_mem_of_tangentRealization (supported_on_closed_subcone _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : IsBoxCone {x : A.M.F | SupportedOn (L j) x ∧ x.mean2 = 0} :=
      ⟨⟨(supported_on_closed_subcone _).1.zero, Filtration2.first_moment_eq_zero2⟩, fun c u hu => ⟨(supported_on_closed_subcone _).1.smul c u hu.1, by
        rw [Filtration2.degree_smul, hu.2, mul_zero]⟩, fun u hu v hVMem => ⟨(supported_on_closed_subcone _).1.box u hu.1 v hVMem.1, by
        rw [Filtration2.degree_box, hu.2, hVMem.2, add_zero]⟩⟩
    have h := (subcone_adapted_product_formulas (B := SignedDigitExpansion.copySupport (L j)) hK (fun x hx => ⟨polar_of_firstMoment_eq_zero hx.2, DigitPartitions.copySupport_on_iff.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, hNonneg6 j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : Setup2)

theorem exists_orthogonal_approximants {Γ Index11 : Type} [Fintype Γ] [Fintype Index11] (evalMap8 : (SampleDomain → Γ) → w.A.M.F) (hEquivariant4 : Eqv evalMap8)
    (hVanish31 : ∀ X, Uniform2 X → (evalMap8 X).mean2 = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (variables : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index11)
    (hU : Uniform2 fun ω i => (variables i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (variables i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (evalMap8 (variables i)) ≤ ε') ∧
      dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => evalMap8 (variables i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, Invariant2 (pair2 (variables j) (auxVar2 j)) u → pairing2 (y i) u = 0 := by
  classical
  obtain ⟨hPairNondegenerate, -⟩ := (nondegenerate_family_iff (E := fun i => pair2 (variables i) (auxVar2 i))).mp hU
  have hFirstNondegenerate : ∀ i, Uniform2 (variables i) := fun i => (nondegenerate_pair_iff.mp (hPairNondegenerate i)).1
  have hFirstDependsOn : ∀ i, DependsOn (variables i) (I i : Set CoordSlot) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose approxPoint4 hRat hSmulDist using fun i => hy₀ (variables i) (hFirstNondegenerate i)
  choose K hK using fun i => exists_support_of_finiteBasic (hRat i).fin
  obtain ⟨g, J, hGStep, hJDisjoint⟩ := exists_disjoint_involutive_swaps Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have hISubsetBiUnion : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (hGStep i (Finset.mem_univ i)).2).2).mono_right (hISubsetBiUnion j)
  have hDisjointI : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have hRenaming : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (hGStep i (Finset.mem_univ i)).1.renaming.1
  have hRenamingFixesFirst : ∀ i, rename2 (g i) (variables i) = variables i := fun i => Renaming.rename_eq_of_disjoint (hRenaming i) (hDisjointI i) (hFirstDependsOn i)
  have hBg : ∀ i, g i • evalMap8 (variables i) = evalMap8 (variables i) := fun i => by rw [hEquivariant4 (g i) (variables i) (hFirstNondegenerate i), hRenamingFixesFirst i]
  have hyL : ∀ i, SupportedOn (I i ∪ J i) (g i • approxPoint4 i) := fun i =>
    SupportedOn.swap_action ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hGStep i (Finset.mem_univ i)).1 (hDisjointI i).symm
  have hUnionProperty : ∀ i, SupportedOn (I i ∪ J i) (evalMap8 (variables i)) := fun i =>
    (hEquivariant4.perm_apply_eq_of_fixes_torsion (hFirstNondegenerate i)).supported_on_of_depends_on ((hFirstDependsOn i).mono (by exact_mod_cast Finset.subset_union_left))
  have hUnionsPairwiseDisjoint : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, hJDisjoint i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have hSmulDistLe : ∀ i, dist (g i • approxPoint4 i) (evalMap8 (variables i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact hSmulDist i
  refine ⟨fun i => g i • approxPoint4 i, fun i => IsRat.g w.additionLawsExistIff (hRat i) (g i), hSmulDistLe, ?_, ?_⟩
  · have hsq := dist_sq_foldr_disjoint_blocks (fun i => I i ∪ J i) (fun i => g i • approxPoint4 i) (fun i => evalMap8 (variables i)) hyL hUnionProperty
      (fun i => (IsRat.g w.additionLawsExistIff (hRat i) (g i)).mean) (fun i => hVanish31 _ (hFirstNondegenerate i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hUnionsPairwiseDisjoint hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • approxPoint4 k) (evalMap8 (variables k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • approxPoint4 k) (evalMap8 (variables k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hSmulDistLe i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (hSmulDistLe ⟨0, hN⟩)
    have h2 : dist (coneSum Finset.univ fun i => g i • approxPoint4 i) (coneSum Finset.univ fun i => evalMap8 (variables i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (coneSum Finset.univ fun i => g i • approxPoint4 i) (coneSum Finset.univ fun i => evalMap8 (variables i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact gram_eq_zero_of_disjoint_support ((hUnionsPairwiseDisjoint hij).mono_right Finset.subset_union_left) (polar_of_firstMoment_eq_zero (IsRat.g w.additionLawsExistIff (hRat i) (g i)).mean)
      (hyL i) (hu.supported_on_of_depends_on (hIn j))

end ZeroEstimates
