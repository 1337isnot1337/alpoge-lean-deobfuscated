/- Reading edition
Shows filtration maps preserve norms and Gaussianity, transport cones and three-point
limits, and pulls modular and Gaussian embeddings back along injective
dimension-preserving maps.
-/

module
public import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
public import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates FiniteRankModel
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)} (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel)
  (h : ∀ A : Ω.Sub Unit, size2 (M := M) (φ.app Unit A) = size2 A)

theorem norm_map_filtration (x : Ω.F) : norm2 (mapFiltration φ h x) = norm2 x := by
  rw [norm2, norm2, ← (isometry_isoTransfer φ h).dist_eq x 0, FiniteRankModel.isoTransfer_zero]

theorem gaussian_map_filtration_iff {x : Ω.F} : MatchedGenerated (mapFiltration φ h x) ↔ MatchedGenerated x := by
  rw [MatchedGenerated, MatchedGenerated, FiniteRankModel.isoTransfer_preserves_total, norm_map_filtration]

theorem Cone.mapFiltration {gen : Set Ω.F} {target2 : Set M.F} (e : ∀ y ∈ gen, mapFiltration φ h y ∈ target2)
    {y : Ω.F} (hy : Cone gen y) : Cone target2 (mapFiltration φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact FiniteRankModel.isoTransfer_zero φ h ▸ .zero
  | box _ _ ih ih' => exact FiniteRankModel.isoTransfer_add φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact FiniteRankModel.isoTransfer_smul φ h c _ ▸ .smul c ih

theorem map_filtration_three_point_family (a b c : Ω.F) :
    (fun v => mapFiltration φ h (threePointFun a b c v)) = threePointFun (mapFiltration φ h a) (mapFiltration φ h b) (mapFiltration φ h c) := by
  ext1 v; unfold threePointFun; split_ifs <;> rfl

theorem projective_limit_eq_of_map_eq {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → Ω.F}
    (e : projectiveLimit p N (fun v => mapFiltration φ h (z v)) = projectiveLimit p N fun v => mapFiltration φ h (z' v)) :
    projectiveLimit p N z = projectiveLimit p N z' := by
  refine LocalModels.ProjectiveFiltration.ext_genericFiber _ _ fun s => (isometry_isoTransfer φ h).injective ?_
  simpa only [generic_fiber_projective_limit, supportFiberLimit_map] using congrArg (LocalModels.ProjectiveFiltration.eval2 · s) e

omit [Fact p.Prime] in
theorem admissible_span_of_finite {s : Set (LevelVector p m)} (hs : s.Finite) : isTame (Submodule.span _ s : Condition p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem admissible_sheared_block (g : LinearGroup p m) (s : ZMod (p ^ (m + 1))) : isTame (skewLattice g s) :=
  admissible_span_of_finite ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {lift11 : Condition p m → Ω.F} {ζ : Condition p m → M.F}
  (e : ∀ N, isTame N → mapFiltration φ h (lift11 N) = ζ N)
include e

private theorem block_value_eq_of_image_eq {N : Condition p m} (hN : isTame N) {y : Ω.F} (hy : ζ N = mapFiltration φ h y) :
    lift11 N = y :=
  (isometry_isoTransfer φ h).injective ((e N hN).trans hy)

private theorem gram_pull_eq {N N' : Condition p m} (hN : isTame N) (hN' : isTame N') :
    pairing2 (lift11 N) (lift11 N') = pairing2 (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', FiniteRankModel.inner_isoTransfer]

private theorem map_pull_span_eq (s : Set (LevelVector p m)) [Finite s] :
    mapFiltration φ h (lift11 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (admissible_span_of_finite (Set.toFinite s))

theorem IsModularEmbedding.pull (mass : Ω.mass2 = M.mass2) (z : IsModularEmbedding m κ ζ) : IsModularEmbedding m κ lift11 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := block_value_eq_of_image_eq φ h e (.inl Submodule.fg_bot) (z.bot.trans (FiniteRankModel.isoTransfer_zero φ h).symm)
  top := block_value_eq_of_image_eq φ h e (.inr cofinite_top) (z.top.trans (FiniteRankModel.isoTransfer_zero φ h).symm)
  mod N N' hN hN' := (isometry_isoTransfer φ h).injective <| by
    rw [FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_add, e N hN, e N' hN', e _ (hN.sup2 hN'), e _ (hN.inf2 hN')]
    exact z.mod N N' hN hN'
  gram_fg_fg N N' hN hN' := (gram_pull_eq φ h e (.inl hN) (.inl hN')).trans (z.gram_fg_fg N N' hN hN')
  gram_fg_cofinite N C hN hC := (gram_pull_eq φ h e (.inl hN) (.inr hC)).trans (z.gram_fg_cofinite N C hN hC)
  gram_cofinite_cofinite C C' hC hC' := (gram_pull_eq φ h e (.inr hC) (.inr hC')).trans (z.gram_cofinite_cofinite C C' hC hC')

theorem map_cone (g : LinearGroup p m) {y : Ω.F} (hy : Cone (lift11 '' {N | Split2 g N}) y) :
    Cone (ζ '' {N | Split2 g N}) (mapFiltration φ h y) := by
  refine Cone.mapFiltration φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.is_tame).symm⟩

theorem IsGaussianEmbedding.pull (mass : Ω.mass2 = M.mass2) (z : IsGaussianEmbedding m κ ζ) : IsGaussianEmbedding m κ lift11 where
  toIsModularEmbedding := IsModularEmbedding.pull φ h e mass z.toIsModularEmbedding
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← FiniteRankModel.isoTransfer_add, FiniteRankModel.inner_isoTransfer] using (z.flat g).add _
          (map_cone φ h e g hx) _ (map_cone φ h e g hy) _ (map_cone φ h e g hw) }
  normal g y hy := (gaussian_map_filtration_iff φ h).1 (z.normal g _ (map_cone φ h e g hy))
  base g := projective_limit_eq_of_map_eq φ h <| by
    simpa only [map_filtration_three_point_family, skewLattice, map_pull_span_eq φ h e] using z.base g
  fibre_property g s := (isometry_isoTransfer φ h).injective <| by
    simpa only [← supportFiberLimit_map, map_filtration_three_point_family, FiniteRankModel.isoTransfer_add, skewLattice, map_pull_span_eq φ h e] using
      z.fibre_property g s

end AuxiliaryTheory.CoordinateModels
