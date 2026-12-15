/- Reading edition
Transports vector filtration systems along equivariant embeddings and finds group elements
that move basis vectors and forms into prescribed positions. It derives cancellation and
fixed-point properties for elements invariant under stabilizers.
-/

module

public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing
import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PushLemmas
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}
  {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair WeightedCopies
theorem gram_nonneg_of_step_gram_nonneg {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} (hx : x.mean2 = 0)
    (h : ∀ t, 0 ≤ pairing2 (Filtration2.indicator2 (y.step t)) x) : 0 ≤ pairing2 y x := by
  rw [Filtration2.inner_eq_integral_centered_step]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem exists_transfer_vector_system (Q : VectorFiltrationSystem a) (i : EquivariantEmbedding a b) :
    ∃ Q' : VectorFiltrationSystem b, ∀ v, Q'.F v = i.toFiltration3 (Q.F v) :=
  ⟨⟨fun v => i.toFiltration3 (Q.F v), fun g d hd => by rw [← i.toFiltration_equivariant, Q.F_equivariant2 g d hd],
    fun c d hc => congrArg i.toFiltration3 (Q.F_smul_weight c d hc), (firstMoment_mapFiltration _ _ _).trans Q.mean,
    (gram_mapFiltration _ _ _ _).trans Q.gram_F_F_eq_zero, by simp only [EquivariantEmbedding.toFiltration3, ← isoTransfer_add, Q.F_add_box_eq]⟩, fun _ => rfl⟩
theorem exists_stabilizer_map_basis_and_form {v : CoordSpace p} {ψ : CoordDual p} (hWitness : coordForm2 p 1 v = 0) (hψ : IsAdmissibleForm p ψ)
    (h : ψ v = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = v ∧ dualAction g (coordForm2 p 0) = ψ ∧ dualAction g (coordForm2 p 1) = coordForm2 p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : coordForm2 p 1 u = 1 := by
    rw [map_sub, map_smul, hWitness, _root_.smul_zero, sub_zero]
    simp [e, coordForm2]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![v, u] ![ψ, coordForm2 p 1]
    (Fin.forall_fin_two.2 ⟨hψ, admissible_coordForm 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, hWitness])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem cancels_of_stabilizer_fixed (X : EquivariantFiltrationPair a) {z : M.F}
    (hz : ∀ g, dualAction g (coordForm2 p 1) = coordForm2 p 1 → a.toFiltration3 g z = z)
    (h : X.cancelsAt 0 z) {v ψ} (hWitness : coordForm2 p 1 v = 0) (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_stabilizer_map_basis_and_form hWitness (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.H_smul_weight _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.F_equivariant2 g _ (e_ne_zero2 0),
    ← X.H_equivariant g _ (admissible_coordForm 0), ← hz g hg]
  exact (mapFiltration_cancelsOnSteps_iff (a.hom g) (a.size2 g Unit)).2 h
theorem dual_action_fixes_basis_filtration (Q : VectorFiltrationSystem a) (g : finitaryGL p) (hg : dualAction g (coordForm2 p 1) = coordForm2 p 1) :
    (a.comp (tau2 p)).toFiltration3 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [GroupAction2.induced_comp, Q.F_equivariant2 _ _ (e_ne_zero2 1), ← formToVector_coordForm, tau_apply_formToVector g (admissible_coordForm 1), hg]

end AuxiliaryTheory.PrimeCoordinates.PushLemmas
