/- Reading edition
Shows that support fiber limits preserve orthogonality, respect represented sums and
renamings, and commute with compatible growth actions under specified support conditions.
-/

module
public import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit
public import P.PrimeCoordinates.O.OppositeRepresentativesOfConeFunctionals
import P.PrimeCoordinates.S.ShearCompatibleVectors
import all P.PrimeCoordinates.E.EventualGramEqualityAndConeTransport

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ThreePointGrowth
open MetricCone CompleteCATZeroSpace PrimeCoordinates ShearSymmetry
variable {p : ℕ} [Fact p.Prime]

section Curves2
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}

theorem supportFiberLimit_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Orthogonal2 n n' (z v)) (s) :
    MetricCone.Orthogonal2 n n' (supportFiberLimit p N z s) :=
  (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).1 (support_fiber_cancels_on_steps p N z s hn fun v hWitness => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk v hWitness))

theorem supportFiberLimit_even_weights {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Orthogonal2 n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    supportFiberLimit p N (fun v => z v ⊞₂ a v • n) s = supportFiberLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  support_fiber_add_smul p N z s hn (fun v hWitness => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn _).2 (hk v hWitness)) a

theorem supportFiberLimit_add_represented {P : Set M.F} (hP : TangentRealization P) {x : OnePoint (PrimeFieldClosure p) → M.F}
    {φ : OnePoint (PrimeFieldClosure p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, RepresentsWithOpposite P (x v) (φ v)) {y : M.F}
    (hy : RepresentsWithOpposite P y fun u => ∑ v ∈ N, φ v u) (s) : supportFiberLimit p N (fun v => z v ⊞₂ x v) s = supportFiberLimit p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, RepresentsWithOpposite P y (fun u => ∑ v ∈ D, φ v u) ∧
      supportFiberLimit p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = supportFiberLimit p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, RepresentsWithOpposite.topPath hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', of_equiv2, par⟩ := (hx a).exists_opposite_orthogonal_on
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hWitness => by
        split_ifs
        exacts [hP.box _ (hz v hWitness) _ (hx v).mem, hz v hWitness]
      have one := supportFiberLimit_even_weights of_equiv2 (fun v hWitness => par _ (mem v hWitness)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.Orthogonal2.box_assoc2 of_equiv2 (supportFiberLimit_orthogonal of_equiv2 (fun v hWitness => par _ (hz v hWitness)) s) (par y hy.mem), ← e, ← one]
      refine supportFiberLimit_congr p _ _ _ _ fun v _ => ?_
      by_cases hWitness : v = a
      · simp [hWitness, ha]
      · simp [hWitness]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.unique2 hy' fun _ _ => rfl, ← e]
  exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => (ite_eq_left hWitness).symm

theorem projectiveLimit_eq_of_eq_off_support (h : ∀ s ∉ N, supportFiberLimit p N z s = supportFiberLimit p N z' s) : projectiveLimit p N z = projectiveLimit p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, norm2 (supportFiberLimit p N z s) = r) → pairing2 (projectiveLimit p N z) (projectiveLimit p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((projectiveLimit p N z).tendsto_gram_genericFiber (projectiveLimit p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [generic_fiber_projective_limit, ← h s hs, inner_self, hr s hs]))
  have left := prod _ fun s _ => (norm_projective_limit_eq_fiber p N z s).symm
  have right := prod _ fun s hs => (congrArg norm2 (h s hs)).trans (norm_projective_limit_eq_fiber p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [dist_sq_eq_norm_sq_sub_inner]
  linarith

theorem supportFiberLimit_primeField (C : Finset (OnePoint (ZMod p))) (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) = fibreInterp p C (fun v => z (embed2 p v)) s :=
  supportFiberLimit_congr p _ _ _ _ fun v hWitness => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hWitness
    rw [Function.leftInverse_invFun (embed2 p).injective]
end Curves2

variable {W : ResidueClosureModel p} {j : ℕ}

theorem smul_supportFiberLimit (σ : RenamingGroup) (N) (z : OnePoint (PrimeFieldClosure p) → W.M.F) (s) :
    σ • supportFiberLimit p N z s = supportFiberLimit p N (fun v => σ • z v) s :=
  (supportFiberLimit_map p _ _ _ (W.act.hom σ) (W.hActDim σ Unit)).symm

variable [W.IsDense] {g : LinearGroup p j} {β : OnePoint (PrimeFieldClosure p) → ℕ →₀ ℝ} {z : OnePoint (PrimeFieldClosure p) → W.M.F}

theorem supportFiberLimit_shear_compatible {d : ℕ} {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, IsShearCompatible d g (β v) (z v)) (s) :
    IsShearCompatible d g (∑ v ∈ N, β v) (supportFiberLimit p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_support_avoiding_odd fun v hWitness => (hz v hWitness).1
  refine isShearCompatible_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    supportFiberLimit_orthogonal (partition_index_opposite _) (fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.1) s, fun σ hσ => ?_⟩
  · rw [smul_supportFiberLimit]
    exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => on v hWitness a I' ha hd
  · rw [← supportFiberLimit_add_represented fixedPolar_isCone (fun v hWitness => mem_polar_of_supported_avoiding (on v hWitness) hI g) (fun v => represents_signedCoordinateSum oddEmbedding g (β v))
      (represents_signedCoordinateSum_finset_sum oddEmbedding g N β), smul_supportFiberLimit]
    exact supportFiberLimit_congr p _ _ _ _ fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.2 σ hσ

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : PrimeCoordinates.Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G)
include h hG

theorem supportFiberLimit_matches_growth {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    EventuallyMatchesGrowth G g (∑ v ∈ N, β v) (supportFiberLimit p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_supported_range g (∑ v ∈ N, β v)] with d a b
  have prec := supportFiberLimit_shear_compatible (fun v hWitness => (a v hWitness).1) s
  refine ⟨prec, le_antisymm (gram_le_gram_weightedSum h hG b.1 b.2 prec) ?_⟩
  rw [gram_weightedSum_sum h hG b.1, ← Finset.sum_congr rfl fun v hWitness => (a v hWitness).2, inner_comm]
  simpa only [inner_comm (hasOppositePairs G d)] using sum_gram_le_supportFiberLimit p N z s (hasOppositePairs G d)

theorem graph_supportFiberLimit_primeField (O : GrowthActionCompatibility D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (embed2 p), EventuallyMatchesGrowth G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.inducedMap (supportFiberLimit p (C.map (embed2 p)) z (embed2 p s)) = supportFiberLimit p (C.map (embed2 p)) (fun v => O.inducedMap (z v)) (embed2 p s) := by
  rw [supportFiberLimit_primeField, supportFiberLimit_primeField]
  exact map_projective_evaluation h hG O.T C (fun v hWitness => hz _ (Finset.mem_map_of_mem _ hWitness)) s

theorem graph_supportFiberLimit_off_support (O : GrowthActionCompatibility D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (embed2 p), EventuallyMatchesGrowth G g (β v) (z v)) {s} (hs : s ∉ C.map (embed2 p)) :
    O.inducedMap (supportFiberLimit p (C.map (embed2 p)) z s) = supportFiberLimit p (C.map (embed2 p)) (fun v => O.inducedMap (z v)) s := by
  refine map_fiber_eq_of_norm_le p _ z O.T.inducedMap (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [norm_supportFiberLimit_indep p _ _ s (embed2 p OnePoint.infty), norm_supportFiberLimit_indep p _ z s (embed2 p OnePoint.infty),
    ← graph_supportFiberLimit_primeField h hG O hz, O.norm_graph_map]

end AuxiliaryTheory.CoordinateModels.ThreePointGrowth
