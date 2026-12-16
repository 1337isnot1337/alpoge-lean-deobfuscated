/- Reading edition
For dense W and Good G, uses row operations for invertible matrices block-zero mod
p to prove subspaceLiftSum G B d = mixedLiftSum G g s d for any adapted basis of B.
-/

module

public import P.PrimeCoordinates.R.ReducedBasesForFiniteCoordinateSpaces
public import P.PrimeCoordinates.B.BoxSumsOverIndependentFamilies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift
def mixedLiftTerm (G : LevelFunction W j) (c : Prop) [Decidable c] : LevelFunction W (j + 1) := fun L => if c then prependDigit G L else G.up (j + 1) L
theorem generator_sum_eq_mixed_lift_sum (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) :
    mixedLiftSum G g s d = coneSum (Finset.range d) fun l => mixedLiftTerm G (l ∈ s) (evenLinearForm (basisImage g l)) := rfl
theorem mixed_lift_of_true (G : LevelFunction W j) {c : Prop} [Decidable c] (hc : c) : mixedLiftTerm G c = prependDigit G := funext fun _ => ite_eq_left hc
theorem mixed_lift_of_false (G : LevelFunction W j) {c : Prop} [Decidable c] (hc : ¬c) : mixedLiftTerm G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem generator_form_nondegenerate (g : LinearGroup p j) (l : ℕ) : Uniform2 (evenLinearForm (basisImage g l)) := nondegenerate_of_nonzero_reduction (reduce_basis_image_ne_zero g l)
theorem generator_forms_independent (g : LinearGroup p j) (s : Finset ℕ) : mutuallyIndep fun i : s => evenLinearForm (basisImage g i) :=
  (uniform_family_iff.1 (nondegenerate_generator_family g (Function.Embedding.subtype (· ∈ s)))).2
theorem independent_of_joint_nondegenerate {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) : mutuallyIndep fun i : (Finset.univ : Finset σ) => E i :=
  (uniform_family_iff.1 (hE.comp (uniform_fibers_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem uniform_pair_of_joint_uniform {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : Uniform2 (pair2 (E a) (E b)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem nondegenerate_update_of_injective {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    Uniform2 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniform_fibers_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem coordLinearForm_sum_smul {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    coordLinearForm q ι (∑ β, c β • a β) = coordLinearCombination c fun β => coordLinearForm q ι (a β) := by
  classical
  funext ω
  rw [coordLinearCombination]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [coordLinearForm]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, linear_form_add, linear_form_smul, ← ih]
theorem linear_combination_update_row {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → SampleDomain → R)
    (a : σ) (r : σ → R) :
    (fun α => coordLinearCombination (M.updateRow a r α) E) = Function.update (fun α => coordLinearCombination (M α) E) a (coordLinearCombination r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : SampleDomain → ZMod (p ^ (j + 1))}
include h hG
theorem mixed_lift_symmetric : EquivariantPolarFamily (mixedLiftTerm G c) := by
  by_cases hc : c
  exacts [mixed_lift_of_true G hc ▸ hG.prepend_digit_symmetric h, mixed_lift_of_false G hc ▸ (hG.up_properties h j.le_succ).1]
theorem mixed_lift_unit_mul (β : (ZMod (p ^ (j + 1)))ˣ) (hL : Uniform2 L) : mixedLiftTerm G c (fun ω => β * L ω) = mixedLiftTerm G c L := by
  by_cases hc : c
  exacts [mixed_lift_of_true G hc ▸ hG.prepend_digit_unit_invariant h β hL, mixed_lift_of_false G hc ▸ (hG.up_properties h j.le_succ).2.2.2.1 β L hL]
theorem mixed_lift_mono (hc : c → c') : Le (mixedLiftTerm G c) (mixedLiftTerm G c') := by
  by_cases h₁ : c
  · rw [mixed_lift_of_true G h₁, mixed_lift_of_true G (hc h₁)]
    exact hG.prepend_digit_flat h
  by_cases h₂ : c'
  · rw [mixed_lift_of_false G h₁, mixed_lift_of_true G h₂]
    exact hG.up_le
  · rw [mixed_lift_of_false G h₁, mixed_lift_of_false G h₂]
    exact (hG.up_properties h j.le_succ).2.1
theorem mixed_lift_le_partition : Le (mixedLiftTerm G c) (partitionValue W) := by
  by_cases hc : c
  exacts [mixed_lift_of_true G hc ▸ hG.prepend_digit_le_partition h, mixed_lift_of_false G hc ▸ (hG.up_properties h j.le_succ).2.2.1]
theorem mixed_lift_box_add_prime_mul (hL : Uniform2 (pair2 L L')) :
    mixedLiftTerm G c (fun ω => L ω + p * L' ω) ⊞₂ mixedLiftTerm G c' L' = mixedLiftTerm G c L ⊞₂ mixedLiftTerm G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (mixed_lift_mono h hG hc).shift_nsmul (mixed_lift_symmetric h hG).eqv (mixed_lift_symmetric h hG).eqv p hL
  · rw [mixed_lift_of_true G (Classical.not_imp.1 hc).1, mixed_lift_of_false G (Classical.not_imp.1 hc).2]
    exact hG.prepend_box_up_shear_invariant h hL
theorem mixed_lift_polar_and_fixed (hL : Uniform2 L) : InFixedPolar (mixedLiftTerm G c L) ∧ Invariant2 L (mixedLiftTerm G c L) := ⟨(mixed_lift_symmetric h hG).inFixedPolar L hL, (mixed_lift_symmetric h hG).eqv.invariant_of_uniform hL⟩

theorem row_add_preserves_joint_and_sum {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : mixedLiftTerm G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ mixedLiftTerm G (b ∈ s) (E b) = mixedLiftTerm G (a ∈ s) (E a) ⊞₂ mixedLiftTerm G (b ∈ s) (E b))
    {E' : σ → SampleDomain → ZMod (p ^ (j + 1))} (hRowAdd : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    Uniform2 (fun ω α => E' α ω) ∧
      coneSum Finset.univ (fun α => mixedLiftTerm G (α ∈ s) (E' α)) = coneSum Finset.univ fun α => mixedLiftTerm G (α ∈ s) (E α) := by
  have u : Uniform2 fun ω α => E' α ω :=
    hRowAdd ▸ nondegenerate_update_of_injective hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → SampleDomain → ZMod (p ^ (j + 1))}, Uniform2 (fun ω α => E α ω) →
      HasCommonFlatCone Finset.univ fun α => mixedLiftTerm G (α ∈ s) (E α) := fun hE =>
    hasCommonFlatCone_of_indep (independent_of_joint_nondegenerate hE) fun α _ => mixed_lift_polar_and_fixed h hG ((uniform_family_iff.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).eq_box_pair_erase (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).eq_box_pair_erase (Finset.mem_univ a) (Finset.mem_univ b) hab, hRowAdd, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (finsetBoxSum_congr fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem mixed_sum_invariant_under_matrix {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, basePDigit p 0 (M a b) = 0) :
    coneSum Finset.univ (fun α => mixedLiftTerm G (α ∈ s) (coordLinearCombination (M α) E)) = coneSum Finset.univ fun α => mixedLiftTerm G (α ∈ s) (E α) := by
  refine (matrix_induction_of_block_zero_mod_p s (fun M => Uniform2 (fun ω α => coordLinearCombination (M α) E ω) ∧
    coneSum Finset.univ (fun α => mixedLiftTerm G (α ∈ s) (coordLinearCombination (M α) E)) = coneSum Finset.univ fun α => mixedLiftTerm G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, coordLinearCombination ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [coordLinearCombination, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : coordLinearCombination ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * coordLinearCombination (M a) E ω := by
      funext ω
      simp [coordLinearCombination, Finset.mul_sum, mul_assoc]
    have hScaledEntry := linear_combination_update_row M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at hScaledEntry
    refine ⟨?_, Eq.trans (finsetBoxSum_congr fun α _ => ?_) e⟩
    · simpa only [← hScaledEntry] using nondegenerate_update_of_injective u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun hScaledEntry α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, mixed_lift_unit_mul h hG β ((uniform_family_iff.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := row_add_preserves_joint_and_sum h hG s u hab 1 (by simpa only [one_mul] using mixed_lift_mono h hG (by tauto) _ _ (uniform_pair_of_joint_uniform u hab))
      ((linear_combination_update_row M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [coordLinearCombination, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := row_add_preserves_joint_and_sum h hG s u hab p (mixed_lift_box_add_prime_mul h hG (uniform_pair_of_joint_uniform u hab))
      ((linear_combination_update_row M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [coordLinearCombination, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem generator_mixed_lift_family (g : LinearGroup p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    HasCommonFlatCone s fun l => mixedLiftTerm G (c l) (evenLinearForm (basisImage g l)) :=
  hasCommonFlatCone_of_indep (Z := fun l => evenLinearForm (basisImage g l)) (generator_forms_independent g s) fun l _ => mixed_lift_polar_and_fixed h hG (generator_form_nondegenerate g l)

theorem generator_sum_eq_permuted_sum (g : LinearGroup p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    mixedLiftSum G g s d = coneSum Finset.univ fun α : Fin d => mixedLiftTerm G ((π α : ℕ) ∈ s) (evenLinearForm (basisImage g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [generator_sum_eq_mixed_lift_sum, ← e]
  exact HasCommonFlatCone.map _ (generator_mixed_lift_family h hG g _ _)

theorem generator_sum_eq_of_same_submodule {g g' : LinearGroup p j} {s s' : Finset ℕ} {d : ℕ} {baseSpace : Submodule (ZMod p) (CoordSpace p)}
    (ha : IsAdaptedBasis g s d baseSpace) (ha' : IsAdaptedBasis g' s' d baseSpace) : mixedLiftSum G g' s' d = mixedLiftSum G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := exists_matrix_coordinate_vectors ha ha'
  have := mixed_sum_invariant_under_matrix h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (nondegenerate_generator_family g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [generator_sum_eq_permuted_sum h hG g' s' π, generator_sum_eq_permuted_sum h hG g s 1]
  refine (finsetBoxSum_congr fun α _ => ?_).trans (this.trans (finsetBoxSum_congr fun α _ => ?_))
  · simp only [mixedLiftTerm, hπ, row, evenLinearForm, coordLinearForm_sum_smul, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSpace auxSpace : Submodule (ZMod p) (CoordSpace p)} {d : ℕ}
include h hG
theorem submodule_value_eq_generator_sum {g : LinearGroup p j} {s} (ha : IsAdaptedBasis g s d baseSpace) : subspaceLiftSum G baseSpace d = mixedLiftSum G g s d := by
  have ex : ∃ basis : LinearGroup p j × Finset ℕ, IsAdaptedBasis basis.1 basis.2 d baseSpace := ⟨(g, s), ha⟩
  rw [subspaceLiftSum, dite_eq_left ex]
  exact generator_sum_eq_of_same_submodule h hG ha ex.choose_spec

end AuxiliaryTheory.PrimeCoordinates
