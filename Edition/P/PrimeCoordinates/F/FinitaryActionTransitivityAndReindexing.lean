/- Reading edition
Shows group action maps are isometries preserving filtration structure, proves finitary GL
acts transitively on vectors and admissible forms, and describes how successor reindexing
moves pair system components.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2
public import P.Filtrations.O.OppositePairBoxCompatibility

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedCopies
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : GroupAction2 Γ M) (g : Γ)
theorem isometry_action : Isometry (a.toFiltration3 g) := isometry_mapFiltration _ _
theorem gram_action2 (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y
theorem normFromZero_action (x : M.F) : norm2 (a.toFiltration3 g x) = norm2 x := norm_mapFiltration _ _ x
theorem action_box (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y
theorem arithmeticAction_smul_apply (t : ℝ≥0) (x : M.F) : a.toFiltration3 g (t • x) = t • a.toFiltration3 g x := isoTransfer_smul _ _ t x
theorem firstMoment_action (x : M.F) : (a.toFiltration3 g x).mean2 = x.mean2 := firstMoment_mapFiltration _ _ x
theorem cancelsOnSteps_action {x y z : M.F} (h : Filtration2.CancelsOnSteps x y z) :
    Filtration2.CancelsOnSteps (a.toFiltration3 g x) (a.toFiltration3 g y) (a.toFiltration3 g z) := (mapFiltration_cancelsOnSteps_iff _ _).2 h

end Action

theorem exists_finitaryGL_of_eval_one {v : CoordSpace p} {ψ : CoordDual p} (hψ : IsAdmissibleForm p ψ) (h : ψ v = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = v ∧ dualAction g (coordForm2 p 0) = ψ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem exists_homogeneous_chart_numerator {v : CoordSpace p} (hWitness : v ≠ 0) : ∃ ψ : CoordDual p, IsAdmissibleForm p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem exists_move_weighted_copies {v : CoordSpace p} (hWitness : v ≠ 0) : ∃ g : finitaryGL p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := exists_homogeneous_chart_numerator hWitness
  exact (exists_finitaryGL_of_eval_one hψ h).imp fun _ => And.left
theorem exists_jointly_surjective_system {u v : CoordSpace p} {φ ψ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ dualAction g (coordForm2 p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem exists_gl_map_two_basis_and_dual {j v : CoordSpace p} {ψ : CoordDual p} (hj : j ≠ 0) (hψ : IsAdmissibleForm p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ dualAction g (coordForm2 p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := exists_admissible_dual_forms ![j, v] hind
  exact exists_jointly_surjective_system (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem exists_finitaryGL_projective_pair {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s ∧ g.1 (e p 1) = projectiveVector t := by
  have z : ∀ r, projectiveForm2 r (projectiveVector (p := p) r) = 0 := fun r => projectiveForm_vector_eq_zero_iff.2 rfl
  have hs : projectiveForm2 t (projectiveVector (p := p) s) ≠ 0 := fun h' => h (projectiveForm_vector_eq_zero_iff.1 h').symm
  have ht : projectiveForm2 s (projectiveVector (p := p) t) ≠ 0 := fun h' => h (projectiveForm_vector_eq_zero_iff.1 h')
  exact (exists_jointly_surjective_system (u := projectiveVector s) (v := projectiveVector t)
    ((admissible_projectiveForm t).smul (inv_ne_zero hs)) ((admissible_projectiveForm s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem embedVector_ne_zero (ι : ℕ ↪ ℕ) {v : CoordSpace p} (hWitness : v ≠ 0) : embedVector ι v ≠ 0 :=
  (map_ne_zero_iff _ (up_injective ι)).2 hWitness
theorem ne_zero_of_form_ne_zero {v : CoordSpace p} {ψ : CoordDual p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem zero_notMem_range_succEmbedding : 0 ∉ Set.range succEmbedding := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem swapCoords_e (i j n : ℕ) : (swapCoords p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  ofFinitaryPerm_e _ _ n
@[simp] theorem dualAction_swapCoords_coordForm (i j n : ℕ) :
    dualAction (swapCoords p i j) (coordForm2 p n) = coordForm2 p (Equiv.swap i j n) := dualAction_ofFinitaryPerm_coordForm _ _ n

variable {a : GroupAction2 (finitaryGL p) M} (G : EquivariantFiltrationPair a)
theorem action_reindexSucc_F (g : finitaryGL p) {v} (hWitness : v ≠ 0) :
    a.toFiltration3 (reindexHom p succEmbedding g) (G.F (embedVector succEmbedding v)) = G.F (embedVector succEmbedding (g.1 v)) := by
  rw [G.F_equivariant2 _ _ (embedVector_ne_zero succEmbedding hWitness), reindexHom_embedVector]
theorem action_reindexSucc_H (g : finitaryGL p) {ψ} (hψ : IsAdmissibleForm p ψ) :
    a.toFiltration3 (reindexHom p succEmbedding g) (G.H (embedForm succEmbedding ψ)) = G.H (embedForm succEmbedding (dualAction g ψ)) :=
  (G.H_equivariant _ _ (hψ.embedForm succEmbedding)).trans (congrArg G.H (dualAction_reindexHom_embedForm succEmbedding g ψ))
theorem action_reindexSucc_f_succ (g : finitaryGL p) (i : ℕ) :
    a.toFiltration3 (reindexHom p succEmbedding g) (G.f (i + 1)) = G.F (embedVector succEmbedding (g.1 (e p i))) := by
  simpa only [embedVector_e, succEmbedding_apply] using action_reindexSucc_F G g (e_ne_zero2 (p := p) i)
theorem action_reindexSucc_h_succ (g : finitaryGL p) (i : ℕ) :
    a.toFiltration3 (reindexHom p succEmbedding g) (G.h (i + 1)) = G.H (embedForm succEmbedding (dualAction g (coordForm2 p i))) := by
  simpa only [embedForm_coordForm, succEmbedding_apply] using action_reindexSucc_H G g (admissible_coordForm (p := p) i)
theorem action_reindexSucc_f_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (G.f 0) = G.f 0 :=
  (G.F_equivariant2 _ _ (e_ne_zero2 0)).trans (congrArg G.F (reindexHom_e_of_notMem_range succEmbedding g zero_notMem_range_succEmbedding))
theorem action_reindexSucc_h_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (G.h 0) = G.h 0 :=
  (G.H_equivariant _ _ (admissible_coordForm 0)).trans (congrArg G.H (reindexHom_fix_coordForm_off_range succEmbedding g zero_notMem_range_succEmbedding))
theorem isOpposite_f_h (i : ℕ) : Filtration2.IsOpposite (G.f i) (G.h i) := G.filtration_compatible (admissible_coordForm i) (by simp)
theorem isOpposite_F_H_succ {v : CoordSpace p} {ψ : CoordDual p} (hψ : IsAdmissibleForm p ψ) (h : ψ v ≠ 0) :
    Filtration2.IsOpposite (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) := G.filtration_compatible (hψ.embedForm succEmbedding) (by rwa [embedForm_embedVector])
theorem F_succ_inv_smul {v : CoordSpace p} {ψ : CoordDual p} (h : ψ v ≠ 0) :
    G.F (embedVector succEmbedding ((ψ v)⁻¹ • v)) = G.F (embedVector succEmbedding v) := by
  rw [map_smul, G.F_smul_weight _ _ (inv_ne_zero h)]
theorem cancelsAt_self_f_of_ne {i j : ℕ} (h : i ≠ j) : G.cancelsAt i (G.f j) :=
  G.compatible_refl.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) (.inl (by simp [h]))
theorem _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantFiltrationPair.Compatible3.cancelsAt_h_of_ne {X : EquivariantFiltrationPair a} (hc : X.Compatible3 G)
    {i j : ℕ} (h : j ≠ i) : G.cancelsAt i (X.h j) :=
  hc.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j) (.inl (by simp [h]))
theorem eq_zero_of_const_gram_cancels (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.cancelsAt (ι i) ξ)
    (ht : ∀ i, pairing2 ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := inner_lower_bound_nonpos_of_growth (fun n => (G.partialBoxSum_norm_sq ι n).2.le) fun i => by
    rw [inner_comm, ht]
  have down : -t ≤ 0 := inner_lower_bound_nonpos_of_growth (fun n => (G.partialBoxSum_norm_sq ι n).1.le) fun i => by
    linarith [(isOpposite_f_h G (ι i)).inner_opposite_eq_neg (hk i), ht i, inner_comm ξ (G.f (ι i))]
  linarith

end AuxiliaryTheory.PrimeCoordinates.WeightedCopies
