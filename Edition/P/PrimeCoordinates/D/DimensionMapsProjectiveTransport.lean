/- Reading edition
Defines identity and composite dimension-preserving maps and refinement states, sets up
projective-line padding vectors and dual forms, and transports the standard basis to each
line via finitary linear automorphisms.
-/

module

public import P.PrimeCoordinates.C.ConjugationLimitExtensions

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
open MetricCone CompleteCATZeroSpace

section State
variable {K : Type} [Field K] {M N P : FiniteRankModel.{0} K}
def identityMap (M : FiniteRankModel.{0} K) : FiniteRankModel.DimensionPreservingMap M M where
  inducedMap _ _ := OrderHom.id
  rank_split_eq _ _ _ := rfl
  split_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  split_sum _ _ := rfl
def compMap (d : FiniteRankModel.DimensionPreservingMap M N) (d' : FiniteRankModel.DimensionPreservingMap N P) : FiniteRankModel.DimensionPreservingMap M P where
  inducedMap ι _ := (d'.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (d'.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  split_top ι _ := by simp [d.split_top, d'.split_top]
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
    σ.d.toFiltration3 (x ⊞₂ n) = σ.d.toFiltration3 x ⊞₂ σ.d.toFiltration3 n ∧ σ.d.toFiltration3 (x ⊞₂ n') = σ.d.toFiltration3 x ⊞₂ σ.d.toFiltration3 n' :=
  have h₁ := map_cancellation_and_gram σ.d (σ.of_equiv2 _ h) hx
  ⟨toFiltration_box_of_gram_le σ.d h₁.2.1.le, toFiltration_box_of_gram_le σ.d h₁.2.2.le⟩

theorem SumProductState.exists_refinement (σ : SumProductState 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, Filtration2.CancelsOnSteps g.1 g.2 V) :
    ∃ τ : SumProductState 𝒢, (∀ x y, pairing2 (σ.d.toFiltration3 x) (σ.d.toFiltration3 y) ≤ pairing2 (τ.d.toFiltration3 x) (τ.d.toFiltration3 y)) ∧
      (∀ z, pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 V) = pairing2 (σ.d.toFiltration3 z) (σ.d.toFiltration3 V)) ∧
      ∀ z x, pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 x ⊞₂ τ.d.toFiltration3 V) =
        pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 x) + pairing2 (τ.d.toFiltration3 z) (τ.d.toFiltration3 V) := by
  obtain ⟨N, c, V', hc⟩ := FiniteRankModel.exists_asymptotic_compatibility σ.N (σ.d.toFiltration3 V)
  have of_equiv2 : ∀ g ∈ 𝒢, Filtration2.IsOpposite ((compMap σ.d c).toFiltration3 g.1) ((compMap σ.d c).toFiltration3 g.2) := fun g hg => by
    rw [compMap_toFiltration, compMap_toFiltration]
    exact (opposite_cancels_map hc (σ.of_equiv2 g hg) (map_cancellation_and_gram σ.d (σ.of_equiv2 g hg) (hV g hg)).1).1
  refine ⟨⟨N, compMap σ.d c, of_equiv2⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [compMap_toFiltration]
  · exact gram_le_gram_toFiltration c _ _
  · exact hc.inner_eq_integral_mul _
  · exact Orthogonal2.inner_box_left_of_compatible hc.of_equiv2 ((hc.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels (σ.d.toFiltration3 x)))
      ((hc.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels (σ.d.toFiltration3 z)))

theorem compatible_box {L : Type*} [CompleteValuedLattice L] {n n' x y : Filtration2 L} (h : Filtration2.IsOpposite n n') (hx : Filtration2.CancelsOnSteps n n' x)
    (hy : Filtration2.CancelsOnSteps n n' y) : Filtration2.CancelsOnSteps n n' (x ⊞₂ y) :=
  (h.compatible_iff_inner_add_eq_zero _).2 (Orthogonal2.box h ((h.compatible_iff_inner_add_eq_zero _).1 hx) ((h.compatible_iff_inner_add_eq_zero _).1 hy))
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
  rw [projectiveForm_padding_eq_one]; exact one_ne_zero
theorem padding_ne_zero (s : OnePoint (ZMod p)) : exists_rel_prime_companion s ≠ 0 := fun h => projectiveForm_padding_ne_zero s (by rw [h, map_zero])
theorem projectiveForm_vector_eq_zero (s : OnePoint (ZMod p)) : projectiveForm2 s (projectiveVector s) = 0 := projectiveForm_vector_eq_zero_iff.2 rfl
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveVector]

theorem exists_finitary_transport (s : OnePoint (ZMod p)) :
    ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s ∧ g.1 (e p 1) = exists_rel_prime_companion s ∧ dualAction g (coordForm2 p 1) = projectiveForm2 s := by
  have hf : IsAdmissibleForm p (dualCoordinate s) := by induction s using OnePoint.rec <;> exact admissible_coordForm _
  obtain ⟨g, hg⟩ := finitaryGL.exists_partition_chain_coordinates ![projectiveVector s, exists_rel_prime_companion s] ![dualCoordinate s, projectiveForm2 s]
    (fun i => by fin_cases i; exacts [hf, admissible_projectiveForm s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [dualCoordinate, projectiveForm2, projectiveVector, exists_rel_prime_companion])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def transportElement (s : OnePoint (ZMod p)) : finitaryGL p := (exists_finitary_transport s).choose
theorem transport_e0 (s : OnePoint (ZMod p)) : (transportElement s).1 (e p 0) = projectiveVector s := (exists_finitary_transport s).choose_spec.1
theorem transport_e1 (s : OnePoint (ZMod p)) : (transportElement s).1 (e p 1) = exists_rel_prime_companion s := (exists_finitary_transport s).choose_spec.2.1
theorem transport_dual (s : OnePoint (ZMod p)) : dualAction (transportElement s) (coordForm2 p 1) = projectiveForm2 s :=
  (exists_finitary_transport s).choose_spec.2.2

theorem span_basis_eq_span_line (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projectiveVector s, exists_rel_prime_companion s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem linearIndependent_e01 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (coordForm2 p 0) h, by simpa using congrArg (coordForm2 p 1) h⟩

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
theorem V_eq_box_line (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) : X.V = X.F (projectiveVector s) ⊞₂ X.F (exists_rel_prime_companion s) :=
  X.box_F_eq_of_span_eq linearIndependent_e01 (span_basis_eq_span_line s)
theorem V_congr_eqv {X Y : EquivariantFiltrationPair a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (e_ne_zero2 0), h.F (e_ne_zero2 1)]
theorem V_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).V = t • X.V := (smul_box t _ _).symm
theorem V_sum {X Y Z : EquivariantFiltrationPair a} (h : IsCompatibleDecomposition X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have of_equiv2 : ∀ i, Filtration2.IsOpposite (Y.f i) (Y.h i) := fun i => Y.filtration_compatible (admissible_coordForm i) (by simp)
  have par : ∀ {W : EquivariantFiltrationPair a}, Compatible3 W Y → ∀ i j, Orthogonal2 (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((of_equiv2 i).compatible_iff_inner_add_eq_zero _).1 (hW.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have hOrthogonalBox : ∀ i, Orthogonal2 (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => Orthogonal2.box (of_equiv2 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (e_ne_zero2 0), h.F (e_ne_zero2 1),
    ← Orthogonal2.box_assoc2 (of_equiv2 1) (Orthogonal2.box (of_equiv2 1) (par h.1 1 0) (par Y.compatible_refl 1 0)) (par h.1 1 1),
    ← Orthogonal2.box_assoc2 (of_equiv2 1) (hOrthogonalBox 1) (par Y.compatible_refl 1 0), box_comm (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← Orthogonal2.box_assoc2 (of_equiv2 0) (par h.1 0 1) (par h.1 0 0), box_comm (X.f 1)]
theorem dist_V_le {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, X.norm_F_eq (e_ne_zero2 1), Y.norm_F_eq (e_ne_zero2 1),
      h.gram_F_F_same (e_ne_zero2 1)]
  rw [V, V]
  linarith [dist_box_eq_of_compatible (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem norm_coordinate_sq_eq_half (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) : norm2 (X.coordinateSetoid s) ^ 2 = norm2 (X.f 0) ^ 2 / 2 := by
  rw [← inner_self, X.compatible_refl.gram_projective_midpoints, ite_eq_left rfl, pairing4, inner_self]
end Frames

end AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
