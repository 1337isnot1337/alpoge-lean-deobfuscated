/- Reading edition
Shows that the support-fibre limit over finitely many projective points preserves
orthogonality, absorbs boxed scalar shifts additively, commutes with renamings, and keeps
shear compatibility, growth matching and graph-subgroup maps.
-/

module
public import P.PrimeCoordinates.S.ShiftedStepFibreInterpolationPart2
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra
import P.PrimeCoordinates.S.ShearCompatibleVectorClosurePart2
import all P.PrimeCoordinates.G.GrowthMatchingClosureLemmasPart2

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WindowEstimates
open MetricCone CompleteCATZeroSpace PrimeCoordinates ShearSymmetry
variable {p : ℕ} [Fact p.Prime]

section InfiniteField
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}

theorem supportFiberLimit_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Orthogonal2 n n' (z v)) (s) :
    MetricCone.Orthogonal2 n n' (supportFiberLimit p N z s) :=
  (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).1 <|
    support_fiber_cancels_on_steps p N z s hn fun v hWitness => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk v hWitness)

theorem support_fiber_limit_add {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Orthogonal2 n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    supportFiberLimit p N (fun v => z v ⊞₂ a v • n) s = supportFiberLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  support_fiber_add_smul p N z s hn (fun v hWitness => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk v hWitness)) a

theorem supportFiberLimit_add_represented {P : Set M.F} (hP : IsBoxCone P) {x : OnePoint (PrimeFieldClosure p) → M.F}
    {φ : OnePoint (PrimeFieldClosure p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, RepresentsWithOpposite P (x v) (φ v))
    {y : M.F} (hy : RepresentsWithOpposite P y fun u => ∑ v ∈ N, φ v u) (s) :
    supportFiberLimit p N (fun v => z v ⊞₂ x v) s = supportFiberLimit p N z s ⊞₂ y := by
  classical
  have step : ∀ D ⊆ N, ∃ y', RepresentsWithOpposite P y' (fun u => ∑ v ∈ D, φ v u) ∧
      supportFiberLimit p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = supportFiberLimit p N z s ⊞₂ y' := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, RepresentsWithOpposite.topPath hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y', hy', e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hn, par⟩ := (hx a).exists_opposite_orthogonal_on
      have one := support_fiber_limit_add (z := fun v => if v ∈ D then z v ⊞₂ x v else z v) hn
        (fun v hWitness => par _ (by split_ifs; exacts [hP.box _ (hz v hWitness) _ (hx v).mem, hz v hWitness]))
        (fun v => if v = a then 1 else 0) s
      simp only [Finset.sum_ite_eq', hD (Finset.mem_insert_self a D), ite_true, one_smul] at one
      refine ⟨y' ⊞₂ x a, (hy'.box hP (hx a)).congr fun u _ => by
        rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.Orthogonal2.box_assoc2 hn (supportFiberLimit_orthogonal hn (fun v hWitness => par _ (hz v hWitness)) s) (par y' hy'.mem),
        ← e, ← one]
      exact supportFiberLimit_congr p _ _ _ _ fun v _ => by by_cases hWitness : v = a <;> simp [hWitness, ha]
  obtain ⟨y', hy', e⟩ := step N subset_rfl
  rw [hy.unique2 hy' fun _ _ => rfl, ← e]
  exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => by simp only [hWitness, ite_true]

theorem projectiveLimit_eq_of_eq_off_support (h : ∀ s ∉ N, supportFiberLimit p N z s = supportFiberLimit p N z' s) : projectiveLimit p N z = projectiveLimit p N z' := by
  have : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hCongrOffN : ∀ {y y' : OnePoint (PrimeFieldClosure p) → M.F}, (∀ s ∉ N, supportFiberLimit p N y s = supportFiberLimit p N y' s) →
      pairing2 (projectiveLimit p N y) (projectiveLimit p N y') = norm2 (projectiveLimit p N y) ^ 2 := fun {y y'} e => by
    refine tendsto_nhds_unique (LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [N.finite_toSet.compl_mem_cofinite] with s hs
    rw [generic_fiber_projective_limit, generic_fiber_projective_limit, ← e s hs, inner_self, ← generic_fiber_projective_limit, LocalModels.ProjectiveFiltration.normFromZero_genericFiber]
  have e₁ := hCongrOffN h
  have e₂ := hCongrOffN fun s hs => (h s hs).symm
  rw [inner_comm] at e₂
  refine dist_le_zero.1 (le_of_eq ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [dist_sq_eq_norm_sq_sub_inner]
  linarith

theorem supportFiberLimit_primeField (C : Finset (OnePoint (ZMod p))) (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) = fibreInterp p C (fun v => z (embed2 p v)) s := by
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hWitness
  simp only [Function.leftInverse_invFun (embed2 p).injective u]

end InfiniteField

variable {W : ResidueClosureModel p} {j : ℕ}

theorem smul_supportFiberLimit (σ : RenamingGroup) (N) (z : OnePoint (PrimeFieldClosure p) → W.M.F) (s) :
    σ • supportFiberLimit p N z s = supportFiberLimit p N (fun v => σ • z v) s :=
  (supportFiberLimit_map p N z s (W.act.hom σ) (W.hActDim σ Unit)).symm

variable [W.IsDense] {g : LinearGroup p j} {β : OnePoint (PrimeFieldClosure p) → ℕ →₀ ℝ} {z : OnePoint (PrimeFieldClosure p) → W.M.F}

theorem supportFiberLimit_shear_compatible {d : ℕ} {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, IsShearCompatible d g (β v) (z v))
    (s) : IsShearCompatible d g (∑ v ∈ N, β v) (supportFiberLimit p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_support_avoiding_odd fun v hWitness => (hz v hWitness).1
  have hz' := fun v hWitness => isShearCompatible_iff.1 (hz v hWitness)
  refine isShearCompatible_iff.2 ⟨⟨I, fun σ I' hσ hIndexSet => ?_, hI⟩,
    supportFiberLimit_orthogonal (partition_index_opposite _) (fun v hWitness => (hz' v hWitness).2.1) s, fun σ hσ => ?_⟩
  · rw [smul_supportFiberLimit]
    exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => on v hWitness σ I' hσ hIndexSet
  ·
    have out := supportFiberLimit_add_represented (s := s) fixedPolar_isCone (fun v hWitness => mem_polar_of_supported_avoiding (on v hWitness) hI g)
      (fun v => represents_signedCoordinateSum oddEmbedding g (β v)) (represents_signedCoordinateSum_finset_sum oddEmbedding g N β)
    rw [← out, smul_supportFiberLimit]
    exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => (hz' v hWitness).2.2 σ hσ

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : PrimeCoordinates.WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
include h hG

theorem supportFiberLimit_matches_growth {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    EventuallyMatchesGrowth G g (∑ v ∈ N, β v) (supportFiberLimit p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_supported_range g (∑ v ∈ N, β v)] with d a b
  have prec := supportFiberLimit_shear_compatible (fun v hWitness => (a v hWitness).1) s
  refine ⟨prec, le_antisymm (gram_le_gram_weightedSum h hG b.1 b.2 prec) ?_⟩
  rw [gram_weightedSum_sum h hG b.1, ← Finset.sum_congr rfl fun v hWitness => (a v hWitness).2]
  simpa only [inner_comm (truncatedSum G d)] using sum_gram_le_supportFiberLimit p N z s (truncatedSum G d)

theorem graph_supportFiberLimit_primeField (O : GrowthActionCompatibility D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (embed2 p), EventuallyMatchesGrowth G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.inducedMap (supportFiberLimit p (C.map (embed2 p)) z (embed2 p s)) =
      supportFiberLimit p (C.map (embed2 p)) (fun v => O.inducedMap (z v)) (embed2 p s) := by
  rw [supportFiberLimit_primeField, supportFiberLimit_primeField]
  exact map_projective_evaluation h hG O.T C (β := fun v => β (embed2 p v))
    (fun v hWitness => hz _ (Finset.mem_map_of_mem _ hWitness)) s

theorem graph_supportFiberLimit_off_support (O : GrowthActionCompatibility D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (embed2 p), EventuallyMatchesGrowth G g (β v) (z v)) {s} (hs : s ∉ C.map (embed2 p)) :
    O.inducedMap (supportFiberLimit p (C.map (embed2 p)) z s) = supportFiberLimit p (C.map (embed2 p)) (fun v => O.inducedMap (z v)) s := by
  refine map_fiber_eq_of_norm_le p _ z O.T.inducedMap (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  have hAtInfinity := graph_supportFiberLimit_primeField h hG O hz OnePoint.infty
  rw [norm_supportFiberLimit_indep p _ _ s (embed2 p OnePoint.infty), ← hAtInfinity, O.T.inducedMap.normOf_transfer,
    norm_supportFiberLimit_indep p _ _ (embed2 p OnePoint.infty) s]

end AuxiliaryTheory.CoordinateModels.WindowEstimates
