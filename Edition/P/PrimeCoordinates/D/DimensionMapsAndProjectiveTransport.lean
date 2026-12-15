/- Reading edition
Defines identity and composition of dimension-preserving maps and states preserving
opposite pairs, then builds finitary linear transports sending basis vectors to projective
and padding vectors, deriving distance and norm identities.
-/

module
public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PrimeWeights
open MetricCone CompleteCATZeroSpace

section State
variable {K : Type} [Field K] {M N P : FiniteRankModel.{0} K}
def identityMap (M : FiniteRankModel.{0} K) : FiniteRankModel.DimensionPreservingMap M M where
  inducedMap _ _ := OrderHom.id
  rank_split_eq _ _ _ := rfl
  graph_subgroup_top_eq _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  split_sum _ _ := rfl
def compMap (d : FiniteRankModel.DimensionPreservingMap M N) (d' : FiniteRankModel.DimensionPreservingMap N P) : FiniteRankModel.DimensionPreservingMap M P where
  inducedMap ι _ := (d'.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (d'.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  graph_subgroup_top_eq ι _ := by simp [d.graph_subgroup_top_eq, d'.graph_subgroup_top_eq]
  map_le t A := (d'.map_le t _).trans ((d'.inducedMap _).mono (d.map_le t A))
  le_comap t B := ((d'.inducedMap _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  split_sum A B := by simp [d.split_sum, d'.split_sum]
theorem compMap_toFiltration (d : FiniteRankModel.DimensionPreservingMap M N) (d' : FiniteRankModel.DimensionPreservingMap N P) (x) :
    (compMap d d').toFiltration3 x = d'.toFiltration3 (d.toFiltration3 x) := rfl
structure SumProductState (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : FiniteRankModel.{0} K
  d : FiniteRankModel.DimensionPreservingMap M N
  of_equiv2 : ∀ g ∈ 𝒢, Filtration2.IsOpposite (d.toFiltration3 g.1) (d.toFiltration3 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def SumProductState.init (h : ∀ g ∈ 𝒢, Filtration2.IsOpposite g.1 g.2) : SumProductState 𝒢 := ⟨M, identityMap M, h⟩
theorem SumProductState.init_toFiltration (h : ∀ g ∈ 𝒢, Filtration2.IsOpposite g.1 g.2) (x) : (SumProductState.init h).d.toFiltration3 x = x := rfl
theorem SumProductState.transfer_add_of_inner_eq (σ : SumProductState 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : Filtration2.CancelsOnSteps n n' x) :
    σ.d.toFiltration3 (x ⊞₂ n) = σ.d.toFiltration3 x ⊞₂ σ.d.toFiltration3 n ∧ σ.d.toFiltration3 (x ⊞₂ n') = σ.d.toFiltration3 x ⊞₂ σ.d.toFiltration3 n' := by
  have o : Filtration2.IsOpposite (σ.d.toFiltration3 n) (σ.d.toFiltration3 n') := σ.of_equiv2 (n, n') h
  have := ((opposite_of_toFiltration_opposite σ.d o).compatible_iff_inner_add_eq_zero x).1 hx
  have := o.inner_add_inner_nonpos (σ.d.toFiltration3 x)
  constructor <;> apply σ.d.transfer_add_of_inner_eq <;> linarith [σ.d.inner_add_inner_nonpos x n, σ.d.inner_add_inner_nonpos x n']
theorem SumProductState.exists_refinement (σ : SumProductState 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, Filtration2.CancelsOnSteps g.1 g.2 V) :
    ∃ τ : SumProductState 𝒢, (∀ x y, pairing2 (σ.d.toFiltration3 x) (σ.d.toFiltration3 y) ≤ pairing2 (τ.d.toFiltration3 x) (τ.d.toFiltration3 y)) ∧
      (∀ z, pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 V) = pairing2 (σ.d.toFiltration3 z) (σ.d.toFiltration3 V)) ∧
      ∀ z x, pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 x ⊞₂ τ.d.toFiltration3 V) =
        pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 x) + pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 V) := by
  obtain ⟨N', d', V', -, hg, -, -, hDim, -⟩ :=
    FiniteRankModel.exists_equivariant_compatible_map σ.N (σ.d.toFiltration3 V) (FiniteRankModel.GroupAction2.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', compMap σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [compMap_toFiltration]
  · have o := σ.of_equiv2 g hg'
    refine hDim _ _ o ((o.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (o.inner_add_inner_nonpos _) ?_))
    linarith [σ.d.inner_add_inner_nonpos V g.1, σ.d.inner_add_inner_nonpos V g.2, ((opposite_of_toFiltration_opposite σ.d o).compatible_iff_inner_add_eq_zero V).1 (hV g hg')]
  exacts [d'.inner_add_inner_nonpos _ _, hg.inner_eq_integral_mul _, hg.of_equiv2.inner_box_left_of_compatible (hg.eval_pairing_cancels _) (hg.eval_pairing_cancels _)]
theorem compatible_box {L : Type*} [CompleteValuedLattice L] {n n' x y : Filtration2 L} (h : Filtration2.IsOpposite n n')
    (hx : Filtration2.CancelsOnSteps n n' x) (hy : Filtration2.CancelsOnSteps n n' y) : Filtration2.CancelsOnSteps n n' (x ⊞₂ y) := h.compatible_box hx hy

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def exists_rel_prime_companion : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def dualCoordinate : OnePoint (ZMod p) → CoordDual p
  | OnePoint.infty => coordForm2 p 1
  | (_ : ZMod p) => coordForm2 p 0
theorem projectiveForm_padding_eq_one (s : OnePoint (ZMod p)) : projectiveForm2 s (exists_rel_prime_companion s) = 1 := by
  induction s using OnePoint.rec <;> simp [projectiveForm2, exists_rel_prime_companion]
theorem projectiveForm_padding_ne_zero (s : OnePoint (ZMod p)) : projectiveForm2 s (exists_rel_prime_companion s) ≠ 0 := by
  simp [projectiveForm_padding_eq_one]
theorem padding_ne_zero (s : OnePoint (ZMod p)) : exists_rel_prime_companion s ≠ 0 := fun h =>
  projectiveForm_padding_ne_zero s (by rw [h, map_zero])
theorem projectiveForm_vector_eq_zero (s : OnePoint (ZMod p)) : projectiveForm2 s (projectiveVector s) = 0 := projectiveForm_vector_eq_zero_iff.2 rfl
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveVector]
theorem exists_finitary_transport (s : OnePoint (ZMod p)) :
    ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s ∧ g.1 (e p 1) = exists_rel_prime_companion s ∧
      dualAction g (coordForm2 p 1) = projectiveForm2 s := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![projectiveVector s, exists_rel_prime_companion s] ![dualCoordinate s, projectiveForm2 s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, dualCoordinate, admissible_coordForm, admissible_projectiveForm])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, dualCoordinate, projectiveVector, exists_rel_prime_companion, projectiveForm2])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def transportElement (s : OnePoint (ZMod p)) : finitaryGL p := (exists_finitary_transport s).choose
theorem transport_e0 (s : OnePoint (ZMod p)) : (transportElement s).1 (e p 0) = projectiveVector s :=
  (exists_finitary_transport s).choose_spec.1
theorem transport_e1 (s : OnePoint (ZMod p)) : (transportElement s).1 (e p 1) = exists_rel_prime_companion s :=
  (exists_finitary_transport s).choose_spec.2.1
theorem transport_dual (s : OnePoint (ZMod p)) : dualAction (transportElement s) (coordForm2 p 1) = projectiveForm2 s :=
  (exists_finitary_transport s).choose_spec.2.2
theorem span_basis_eq_span_line (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projectiveVector s, exists_rel_prime_companion s} := by
  induction s using OnePoint.rec with
  | infty => simp only [projectiveVector, exists_rel_prime_companion]; rw [Set.pair_comm]
  | coe s =>
    simp only [projectiveVector, exists_rel_prime_companion]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem linearIndependent_e01 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (coordForm2 p 0) h, by simpa using congrArg (coordForm2 p 1) h⟩

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
theorem V_eq_box_line (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) : X.V = X.F (projectiveVector s) ⊞₂ X.F (exists_rel_prime_companion s) :=
  X.box_F_eq_of_span_eq linearIndependent_e01 (span_basis_eq_span_line s)
theorem V_congr_eqv {X Y : EquivariantFiltrationPair a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (e_ne_zero2 1))
theorem V_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).V = t • X.V := (smul_box t _ _).symm
theorem V_sum {X Y Z : EquivariantFiltrationPair a} (h : IsCompatibleSum X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (U.f i) (U.h i) := U.filtration_compatible (admissible_coordForm i) (by simp)
  have k {U W : EquivariantFiltrationPair a} (hc : Compatible3 U W) (i j : ℕ) : W.cancelsAt j (U.f i) :=
    hc.cancelsOnSteps_F (admissible_coordForm j) (by simp) (e_ne_zero2 i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (e_ne_zero2 0), h.F (e_ne_zero2 1),
    ← (o Y 1).box_add_assoc ((o Y 1).compatible_box (k h.1 0 1) (k Y.compatible_refl 0 1)) (k h.1 1 1),
    (o X 1).box_add_assoc (k X.compatible_refl 0 1) (k h.1.symm 0 1), box_comm (Y.f 0) (X.f 1),
    ← (o Y 0).box_add_assoc (k h.1 0 0) (k h.1 1 0),
    (o Y 1).box_add_assoc ((o Y 1).compatible_box (k h.1 0 1) (k h.1 1 1)) (k Y.compatible_refl 0 1)]
theorem dist_V_le {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, X.norm_from_zero_filtration_eq (e_ne_zero2 1), Y.norm_from_zero_filtration_eq (e_ne_zero2 1), h.gram_F_F_same (e_ne_zero2 1)]
  exact (dist_box_eq_of_compatible _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem norm_coordinate_sq_eq_half (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) :
    norm2 (X.coordinateSetoid s) ^ 2 = norm2 (X.f 0) ^ 2 / 2 := by
  rw [← inner_self, ← inner_self, X.compatible_refl.gram_projective_midpoints s s]; simp [pairing4]

end Frames

end AuxiliaryTheory.PrimeCoordinates.PrimeWeights
