/- Reading edition
Given per-block rational approximants close to images of nondegenerate coordinates with
disjoint dependency sets, produces rational points whose box sum stays within the
square-root error plus |β|·δ.
-/

module

public import P.ZeroEstimates.D.DisjointSupportPolarApproximation

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZetaTheory.ParameterEstimates.BoxSumAssembly
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_rational_points_sum_close {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (evalMap8 : ∀ b, (SampleDomain → Γ b) → w.W.M.F) (hEquivariant4 : ∀ b, Eqv (evalMap8 b)) (hMeanZero9 : ∀ b X, Uniform2 X → InFixedPolar (evalMap8 b X))
    {R δ : ℝ} (D e : β → ℝ) (inputVars : ∀ b, SampleDomain → Γ b) (hXNondeg7 : ∀ b, Uniform2 (inputVars b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (evalMap8 b (inputVars b)) ≤ e b ∧ norm2 (fixedProj y₀) ≤ δ)
    (I : β → Finset CoordSlot) (hDepends9 : ∀ b, DependsOn (inputVars b) (I b : Set CoordSlot))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (coneSum Finset.univ y) (coneSum Finset.univ fun b => evalMap8 b (inputVars b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose approxPoint4 hRat hSmulDist hApprox25 using hy₀
  choose K hK using fun b => FiniteBasic.exists_support_of_finiteBasic w.toExt (hRat b).fin
  obtain ⟨g, J, hRenamingFamily, hDisjointFamily⟩ := exists_disjoint_involutive_swaps Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have hISubsetUnion : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (hRenamingFamily a (Finset.mem_univ a)).2).2).mono_right (hISubsetUnion c)
  have hDisjointI : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have hRenaming : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (hRenamingFamily b (Finset.mem_univ b)).1.renaming.1
  have hRenameFixed : ∀ b, rename2 (g b) (inputVars b) = inputVars b := fun b => Renaming.rename_eq_of_disjoint (hRenaming b) (hDisjointI b) (hDepends9 b)
  have hBg : ∀ b, g b • evalMap8 b (inputVars b) = evalMap8 b (inputVars b) := fun b => by
    rw [hEquivariant4 b (g b) (inputVars b) (hXNondeg7 b), hRenameFixed b]
  have hyL : ∀ b, SupportedOn (I b ∪ J b) (g b • approxPoint4 b) := fun b =>
    SupportedOn.swap_action ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hRenamingFamily b (Finset.mem_univ b)).1 (hDisjointI b).symm
  have hUnionSupport : ∀ b, SupportedOn (I b ∪ J b) (evalMap8 b (inputVars b)) := fun b =>
    ((hEquivariant4 b).perm_apply_eq_of_fixes_torsion (hXNondeg7 b)).supported_on_of_depends_on ((hDepends9 b).mono (by exact_mod_cast Finset.subset_union_left))
  have hPairwiseDisjoint : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, hDisjointFamily a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have hDistLeError : ∀ b, dist (g b • approxPoint4 b) (evalMap8 b (inputVars b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact hSmulDist b
  have hyp : ∀ b, fixedProj (g b • approxPoint4 b) = fixedProj (approxPoint4 b) := fun b => (fixed_proj_invariant_and_fixed (g b) (approxPoint4 b)).1
  have hB0 : ∀ b, InFixedPolar (evalMap8 b (inputVars b)) := fun b => hMeanZero9 b _ (hXNondeg7 b)
  have hListSumEq : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • approxPoint4 b, fun b => Setup2.IsRat.g w (hRat b) (g b), ?_⟩
  have h1 : dist (coneSum Finset.univ fun b => g b • approxPoint4 b) (coneSum Finset.univ fun b => w.adjustFiltration (g b • approxPoint4 b)) ≤
      Fintype.card β * δ := by
    refine (FiniteBasic.dist_foldr_box_sum_le_sum_dist _ _ _).trans ?_
    rw [hListSumEq]
    have : ∀ b, dist (g b • approxPoint4 b) (w.adjustFiltration (g b • approxPoint4 b)) ≤ δ := fun b => by
      rw [dist_comm, (w.polar_part_decomposition (g b • approxPoint4 b)).2.2, hyp b]; exact hApprox25 b
    calc ∑ b, dist (g b • approxPoint4 b) (w.adjustFiltration (g b • approxPoint4 b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := dist_sq_foldr_disjoint_blocks (h := w.toLocalExpansionData) (fun b => I b ∪ J b) (fun b => w.adjustFiltration (g b • approxPoint4 b))
    (fun b => evalMap8 b (inputVars b)) (fun b => (w.polar_part_preserves_support (g b • approxPoint4 b) (I b ∪ J b) (inputVars b)).1 (hyL b)) hUnionSupport
    (fun b => (w.polar_part_decomposition (g b • approxPoint4 b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hPairwiseDisjoint hac)
  have hrd : ∀ b, dist (w.adjustFiltration (g b • approxPoint4 b)) (evalMap8 b (inputVars b)) ≤ e b := fun b => by
    calc dist (w.adjustFiltration (g b • approxPoint4 b)) (evalMap8 b (inputVars b)) = dist (w.adjustFiltration (g b • approxPoint4 b)) (w.adjustFiltration (evalMap8 b (inputVars b))) := by
          rw [w.polar_part_eq_self_of_polar _ (hB0 b)]
      _ ≤ dist (g b • approxPoint4 b) (evalMap8 b (inputVars b)) := w.polar_part_lipschitz _ _
      _ ≤ e b := hDistLeError b
  have hs : ∑ b, dist (w.adjustFiltration (g b • approxPoint4 b)) (evalMap8 b (inputVars b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have hSumDistSqBound : dist (coneSum Finset.univ fun b => w.adjustFiltration (g b • approxPoint4 b)) (coneSum Finset.univ fun b => evalMap8 b (inputVars b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (coneSum Finset.univ fun b => w.adjustFiltration (g b • approxPoint4 b)) (coneSum Finset.univ fun b => evalMap8 b (inputVars b)) ^ 2 =
        ∑ b, dist (w.adjustFiltration (g b • approxPoint4 b)) (evalMap8 b (inputVars b)) ^ 2 := by
      rw [← hListSumEq]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (coneSum Finset.univ fun b => w.adjustFiltration (g b • approxPoint4 b)) (coneSum Finset.univ fun b => evalMap8 b (inputVars b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hSumDistSqBound
  linarith [dist_triangle (coneSum Finset.univ fun b => g b • approxPoint4 b)
    (coneSum Finset.univ fun b => w.adjustFiltration (g b • approxPoint4 b)) (coneSum Finset.univ fun b => evalMap8 b (inputVars b))]

end ZetaTheory.ParameterEstimates.BoxSumAssembly
