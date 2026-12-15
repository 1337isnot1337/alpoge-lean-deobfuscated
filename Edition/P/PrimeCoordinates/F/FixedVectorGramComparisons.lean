/- Reading edition
Combines invariance under reindexed finitary actions with cancellation facts to compare
Gram pairings of base and H vectors against fixed elements, deducing vanishing Gram values
and cancellation on later steps.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData
public import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedCopies
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X G : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cancelsAt_of_defect_nonpos {i : ℕ} {z : M.F} (h : sectionMassDefect (G.f i) (G.h i) z ≤ 0) :
    G.cancelsAt i z := (isOpposite_f_h G i).cancels_of_le_either (by unfold sectionMassDefect at h; linarith)

theorem action_reindexSucc_H_zero {g : finitaryGL p} {j : CoordSpace p} (hg : g.1 (e p 0) = j) :
    a.toFiltration3 (reindexHom p succEmbedding g) Φ.H₀ = Φ.H j := by subst hg; exact Φ.H_equivariant g _ (e_ne_zero2 0)

theorem gram_H_of_reindexSucc_fixed {z : M.F} (hz : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z = z) {j : CoordSpace p} (hj : j ≠ 0) :
    pairing2 (Φ.H j) z = pairing2 Φ.H₀ z := by
  obtain ⟨g, hg⟩ := exists_move_weighted_copies hj
  simpa only [hz, action_reindexSucc_H_zero Φ hg] using gram_action2 a (reindexHom p succEmbedding g) Φ.H₀ z

theorem norm_H_eq {j : CoordSpace p} (hj : j ≠ 0) : norm2 (Φ.H j) = norm2 Φ.H₀ := by
  obtain ⟨g, hg⟩ := exists_move_weighted_copies hj
  simpa only [action_reindexSucc_H_zero Φ hg] using normFromZero_action a (reindexHom p succEmbedding g) Φ.H₀

theorem gram_H_base_eq_norm_sq {j : CoordSpace p} (hj : j ≠ 0) : pairing2 (Φ.H j) Φ.b = norm2 Φ.b ^ 2 :=
  (gram_H_of_reindexSucc_fixed Φ Φ.action_b_eq hj).trans (Φ.swap_action.inner_limit_eq_norm_sq 0)

private theorem gram_H_zero_le_gram_base_of_fixed {z : M.F} (hz : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z = z) :
    pairing2 Φ.H₀ z ≤ pairing2 Φ.b z :=
  Φ.swap_action.le_inner_limit_of_eventually (.of_forall fun n => (gram_H_of_reindexSucc_fixed Φ hz (e_ne_zero2 n)).ge)

theorem gram_base_eq_gram_H_zero {z z' : M.F} (hz : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z = z)
    (hz' : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z' = z')
    (le : pairing2 Φ.b z + pairing2 Φ.b z' ≤ 0) (h : pairing2 Φ.H₀ z + pairing2 Φ.H₀ z' = 0) : pairing2 Φ.b z = pairing2 Φ.H₀ z := by
  linarith [gram_H_zero_le_gram_base_of_fixed Φ hz, gram_H_zero_le_gram_base_of_fixed Φ hz']

theorem firstMoment_base_eq_H_zero : Φ.b.mean2 = Φ.H₀.mean2 := by
  have key (c : ℝ) : c * Φ.H₀.mean2 ≤ c * Φ.b.mean2 := by
    rw [← Filtration2.inner_const_left c Φ.b, inner_comm]
    refine Φ.swap_action.le_inner_limit_of_eventually (.of_forall fun n => ?_)
    obtain ⟨g, hg⟩ := exists_move_weighted_copies (e_ne_zero2 (p := p) n)
    show _ ≤ pairing2 (Φ.H (e p n)) _
    rw [inner_comm, Filtration2.inner_const_left, ← action_reindexSucc_H_zero Φ hg, firstMoment_action]
  linarith [key 1, key (-1)]

theorem cancelsAt_zero_H (h : G.cancelsAt 0 Φ.H₀) {j : CoordSpace p} (hj : j ≠ 0) : G.cancelsAt 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := exists_move_weighted_copies hj
  simpa only [action_reindexSucc_f_zero, action_reindexSucc_h_zero, action_reindexSucc_H_zero Φ hg] using cancelsOnSteps_action a (reindexHom p succEmbedding g) h

theorem cancelsAt_zero_base (h : G.cancelsAt 0 Φ.H₀) : G.cancelsAt 0 Φ.b :=
  Φ.swap_action.limit_mem_of_eventually_mem (compatible_set_closed (isOpposite_f_h G 0)) (.of_forall fun n => cancelsAt_zero_H Φ h (e_ne_zero2 n))

theorem gram_base_f_zero_eq (h : G.cancelsAt 0 Φ.H₀) : pairing2 Φ.b (G.f 0) = pairing2 Φ.H₀ (G.f 0) :=
  gram_base_eq_gram_H_zero Φ (action_reindexSucc_f_zero G) (action_reindexSucc_h_zero G) ((isOpposite_f_h G 0).inner_add_inner_nonpos _) ((isOpposite_f_h G 0).admissible_of_choice h)

section AvoidsZeroDirection
variable (h : G.cancelsAt 2 Φ.H₀)
include h

theorem cancelsOnSteps_and_gram_H_eq_h_two {j v : CoordSpace p} {ψ : CoordDual p} (hj : j ≠ 0) (hψ : IsAdmissibleForm p ψ) (h0 : ψ j = 0)
    (hWitness : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) (Φ.H j) ∧
      pairing2 (Φ.H j) (G.H (embedForm succEmbedding ψ)) = pairing2 Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_gl_map_two_basis_and_dual (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [hWitness])
  have hk := cancelsOnSteps_action a (reindexHom p succEmbedding g) h
  rw [action_reindexSucc_f_succ G g 1, action_reindexSucc_h_succ G g 1, hg₁, hg₂, F_succ_inv_smul G hWitness, action_reindexSucc_H_zero Φ hg₀] at hk
  exact ⟨hk, by rw [← gram_action2 a (reindexHom p succEmbedding g) Φ.H₀ (G.h 2), action_reindexSucc_h_succ G g 1, hg₂, action_reindexSucc_H_zero Φ hg₀]⟩

theorem gram_H_zero_h_two_eq_zero : pairing2 Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := cancelsOnSteps_and_gram_H_eq_h_two Φ h (v := e p (i + 1)) (e_ne_zero2 0) (admissible_coordForm (i + 1))
    (by simp) (by simp)
  simp only [embedVector_e, embedForm_coordForm] at k
  exact eq_zero_of_const_gram_cancels G (succEmbedding.trans succEmbedding) (fun i => (k i).1) fun i => (k i).2

theorem cancelsOnSteps_and_gram_H_eq_zero {j v : CoordSpace p} {ψ : CoordDual p} (hj : j ≠ 0) (hψ : IsAdmissibleForm p ψ) (h0 : ψ j = 0)
    (hWitness : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) (Φ.H j) ∧ pairing2 (Φ.H j) (G.H (embedForm succEmbedding ψ)) = 0 :=
  (cancelsOnSteps_and_gram_H_eq_h_two Φ h hj hψ h0 hWitness).imp_right (·.trans (gram_H_zero_h_two_eq_zero Φ h))

theorem cancelsOnSteps_F_H_succ_base {v : CoordSpace p} {ψ : CoordDual p} (hψ : IsAdmissibleForm p ψ) (hWitness : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) Φ.b :=
  Φ.swap_action.limit_mem_of_eventually_mem (compatible_set_closed (isOpposite_F_H_succ G hψ hWitness))
    (hψ.2.mono fun n hn => (cancelsOnSteps_and_gram_H_eq_zero Φ h (e_ne_zero2 n) hψ hn hWitness).1)

theorem cancelsAt_succ_base (i : ℕ) : G.cancelsAt (i + 1) Φ.b := by
  simpa using cancelsOnSteps_F_H_succ_base Φ h (v := e p i) (admissible_coordForm i) (by simp)

theorem gram_base_F_H_succ_eq_zero {v : CoordSpace p} {ψ : CoordDual p} (hψ : IsAdmissibleForm p ψ) (hWitness : ψ v ≠ 0) :
    pairing2 Φ.b (G.F (embedVector succEmbedding v)) = 0 ∧ pairing2 Φ.b (G.H (embedForm succEmbedding ψ)) = 0 := by
  have move {v : CoordSpace p} {ψ : CoordDual p} (hψ : IsAdmissibleForm p ψ) (hWitness : ψ v ≠ 0) :
      pairing2 Φ.b (G.H (embedForm succEmbedding ψ)) = pairing2 Φ.b (G.h 1) := by
    obtain ⟨g, -, hg⟩ := exists_finitaryGL_of_eval_one (v := (ψ v)⁻¹ • v) hψ (by simp [hWitness])
    simpa only [Φ.action_b_eq, action_reindexSucc_h_succ G g 0, hg] using gram_action2 a (reindexHom p succEmbedding g) Φ.b (G.h 1)
  have h₁ : pairing2 Φ.b (G.h 1) = 0 := eq_zero_of_const_gram_cancels G succEmbedding (cancelsAt_succ_base Φ h) fun i => by
    simpa using move (v := e p i) (admissible_coordForm i) (by simp)
  have hH := (move hψ hWitness).trans h₁
  exact ⟨by linarith [(isOpposite_F_H_succ G hψ hWitness).inner_opposite_eq_neg (cancelsOnSteps_F_H_succ_base Φ h hψ hWitness)], hH⟩

theorem gram_base_f_h_succ_eq_zero (i : ℕ) : pairing2 Φ.b (G.f (i + 1)) = 0 ∧ pairing2 Φ.b (G.h (i + 1)) = 0 := by
  simpa using gram_base_F_H_succ_eq_zero Φ h (v := e p i) (admissible_coordForm i) (by simp)

end AvoidsZeroDirection

end AuxiliaryTheory.PrimeCoordinates.WeightedCopies
