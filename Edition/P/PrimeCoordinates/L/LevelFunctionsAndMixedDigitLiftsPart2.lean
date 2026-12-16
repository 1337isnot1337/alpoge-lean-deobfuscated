/- Reading edition
Defines a prepend-or-raise construction on level functions indexed by digit depth, shows
mixed lift sums are symmetric, invariant under unit scaling and unimodular coordinate
changes, and depend only on adapted data.
-/

module

public import P.PrimeCoordinates.A.AdaptedBasesForFinitaryLinearGroupsPart2
public import P.PrimeCoordinates.I.IndependentFlatConeBoxSums

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift

def point2 (G : LevelFunction W j) (c : Prop) [Decidable c] : LevelFunction W (j + 1) :=
  fun L => if c then prependDigit G L else G.up (j + 1) L

theorem generator_sum_eq_mixed_lift_sum (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) :
    mixedLiftSum G g s d = coneSum (Finset.range d) fun l => point2 G (l ∈ s) (evenLinearForm (survives g l)) := rfl

theorem mixed_lift_of_true (G : LevelFunction W j) {c : Prop} [Decidable c] (hc : c) : point2 G c = prependDigit G :=
  funext fun _ => by simp [point2, hc]

theorem mixed_lift_of_false (G : LevelFunction W j) {c : Prop} [Decidable c] (hc : ¬c) : point2 G c = G.up (j + 1) :=
  funext fun _ => by simp [point2, hc]

theorem generator_form_nondegenerate (g : LinearGroup p j) (l : ℕ) : Uniform2 (evenLinearForm (survives g l)) := nondegenerate_of_nonzero_reduction (reduce_basis_image_ne_zero g l)

theorem generator_forms_independent (g : LinearGroup p j) (s : Finset ℕ) : mutuallyIndep fun i : s => evenLinearForm (survives g i) :=
  (nondegenerate_family_iff.1 (nondegenerate_generator_family g (Function.Embedding.subtype (· ∈ s)))).2

theorem independent_of_joint_nondegenerate {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) : mutuallyIndep fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (nondegenerate_family_iff.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem nondegenerate_fin_two_iff_pair {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → SampleDomain → Γ} (hE : Uniform2 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    Uniform2 (pair2 (E a) (E b)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem nondegenerate_update_of_injective {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    Uniform2 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have hNonzero : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w hNonzero (by simpa [F] using congrFun hvw i)
    · exact hNonzero i hi
  convert hE.comp (uniform_fibers_equiv (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem box_add_nat_mul_eq_of_le {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (SampleDomain → Γ) → W.M.F} (hxy : Le x y)
    {L L' : SampleDomain → Γ} (hL : Uniform2 (pair2 L L')) (k : ℕ) :
    MetricCone.box (x fun ω => L ω + k * L' ω) (y L') = MetricCone.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : Uniform2 (pair2 (fun ω => L ω + k * L' ω) L') := hL.comp (uniform_fibers_equiv
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem direct_sum_transpose_mul_form {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    tripleForm q ι (∑ β, c β • a β) = ratio_scalar_descends c fun β => tripleForm q ι (a β) := by
  funext ω
  simp only [tripleForm, ratio_scalar_descends]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem linear_combination_update_row {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → SampleDomain → R) (a : σ) (r : σ → R) :
    (fun α => ratio_scalar_descends (M.updateRow a r α) E) = Function.update (fun α => ratio_scalar_descends (M α) E) a (ratio_scalar_descends r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : SampleDomain → ZMod (p ^ (j + 1))}

include h hG

theorem mixed_lift_symmetric : EquivariantPolarFamily (point2 G c) :=
  if hc : c then mixed_lift_of_true G hc ▸ hG.prepend_digit_symmetric h else mixed_lift_of_false G hc ▸ (hG.up_properties h (Nat.le_succ j)).1

theorem mixed_lift_unit_mul (β : (ZMod (p ^ (j + 1)))ˣ) (hL : Uniform2 L) :
    point2 G c (fun ω => β * L ω) = point2 G c L :=
  if hc : c then mixed_lift_of_true G hc ▸ hG.prepend_digit_unit_invariant h β hL
  else mixed_lift_of_false G hc ▸ (hG.up_properties h (Nat.le_succ j)).2.2.2.1 β L hL

theorem dyadic_indicator_sum_le_four_mul_sq (hc : c → c') : Le (point2 G c) (point2 G c') := by
  by_cases h1 : c
  · rw [mixed_lift_of_true G h1, mixed_lift_of_true G (hc h1)]; exact hG.prepend_digit_flat h
  · rw [mixed_lift_of_false G h1]
    by_cases h2 : c'
    · rw [mixed_lift_of_true G h2]; exact hG.upLe
    · rw [mixed_lift_of_false G h2]; exact (hG.up_properties h (Nat.le_succ j)).2.1

theorem mixed_lift_le_partition : Le (point2 G c) (partitionValue W) :=
  if hc : c then mixed_lift_of_true G hc ▸ hG.prepend_digit_le_partition h else mixed_lift_of_false G hc ▸ (hG.up_properties h (Nat.le_succ j)).2.2.1

theorem mixed_lift_box_add_prime_mul (hL : Uniform2 (pair2 L L')) :
    point2 G c (fun ω => L ω + p * L' ω) ⊞₂ point2 G c' L' = point2 G c L ⊞₂ point2 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact box_add_nat_mul_eq_of_le (dyadic_indicator_sum_le_four_mul_sq h hG (fun _ => hd)) hL p
    · rw [mixed_lift_of_true G hc, mixed_lift_of_false G hd]; exact hG.prepend_box_up_shear_invariant h hL
  · exact box_add_nat_mul_eq_of_le (dyadic_indicator_sum_le_four_mul_sq h hG (fun e => absurd e hc)) hL p

theorem point_to_model_spec (hL : Uniform2 L) : InFixedPolar (point2 G c L) ∧ Invariant2 L (point2 G c L) :=
  ⟨(mixed_lift_symmetric h hG).outputNode L hL, fun g hg => by rw [(mixed_lift_symmetric h hG).eqv g L hL, hg]⟩

theorem row_add_preserves_joint_and_sum {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : point2 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ point2 G (b ∈ s) (E b) =
      point2 G (a ∈ s) (E a) ⊞₂ point2 G (b ∈ s) (E b))
    {E' : σ → SampleDomain → ZMod (p ^ (j + 1))}
    (hRenamed : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    Uniform2 (fun ω α => E' α ω) ∧
      coneSum Finset.univ (fun α => point2 G (α ∈ s) (E' α)) =
        coneSum Finset.univ fun α => point2 G (α ∈ s) (E α) := by
  have hU : Uniform2 (fun ω α => E' α ω) := hRenamed ▸ nondegenerate_update_of_injective hE a (fun v => v a + m * v b)
    fun v w hNonzero hvw => add_right_cancel (hNonzero b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → SampleDomain → _}, (Uniform2 fun ω α => F α ω) →
      HasCommonFlatCone Finset.univ fun α => point2 G (α ∈ s) (F α) := fun hF =>
    hasCommonFlatCone_of_indep (independent_of_joint_nondegenerate hF) fun i _ => point_to_model_spec h hG ((nondegenerate_family_iff.1 hF).1 i)
  rw [(fl hU).eq_box_pair_erase (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).eq_box_pair_erase (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst hRenamed
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact finsetBoxSum_congr fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem mixed_sum_invariant_under_matrix {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, slotCompression p 0 (M a b) = 0) :
    coneSum Finset.univ (fun α => point2 G (α ∈ s) (ratio_scalar_descends (M α) E)) =
      coneSum Finset.univ fun α => point2 G (α ∈ s) (E α) := by
  have hRatioAdd : ∀ a b, ratio_scalar_descends (a + b) E = fun ω => ratio_scalar_descends a E ω + ratio_scalar_descends b E ω :=
    fun a b => funext fun ω => by simp [ratio_scalar_descends, add_mul, Finset.sum_add_distrib]
  have hRatioSmul : ∀ t (a : σ → _), ratio_scalar_descends (t • a) E = fun ω => t * ratio_scalar_descends a E ω :=
    fun t a => funext fun ω => by simp [ratio_scalar_descends, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => ratio_scalar_descends (g.updateRow l r β) E ω) = ratio_scalar_descends (g l) E ω),
      (Uniform2 fun ω α => ratio_scalar_descends (g.updateRow l r α) E ω) → Uniform2 fun ω α => ratio_scalar_descends (g α) E ω := by
    intro g l r φ hφ hw hn
    convert nondegenerate_update_of_injective hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have hMatrixRatioNondeg : Uniform2 fun ω α => ratio_scalar_descends (M α) E ω := by
    convert hE.comp (uniform_fibers_equiv (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine matrix_induction_of_block_zero_mod_p s (fun g => (Uniform2 fun ω α => ratio_scalar_descends (g α) E ω) →
      coneSum Finset.univ (fun α => point2 G (α ∈ s) (ratio_scalar_descends (g α) E)) =
        coneSum Finset.univ fun α => point2 G (α ∈ s) (E α))
    (fun _ => finsetBoxSum_congr fun α _ => by
      rw [show ratio_scalar_descends ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [ratio_scalar_descends, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs hMatrixRatioNondeg
  · intro g l β ih hn
    have hp : Uniform2 fun ω α => ratio_scalar_descends (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [hRatioSmul]) hn
    rw [← ih hp]
    refine finsetBoxSum_congr fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, hRatioSmul]; exact mixed_lift_unit_mul h hG β ((nondegenerate_family_iff.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' hGSpec ih hn
    have hp : Uniform2 fun ω α => ratio_scalar_descends (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w hWitness hvw => sub_left_inj.1 (hWitness l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, hRatioAdd]) hn
    rw [← ih hp]
    refine (row_add_preserves_joint_and_sum h hG s hp hll' 1 ?_ ?_).2
    · have hle := dyadic_indicator_sum_le_four_mul_sq h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (nondegenerate_fin_two_iff_pair hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, hRatioAdd, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : Uniform2 fun ω α => ratio_scalar_descends (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w hWitness hvw => sub_left_inj.1 (hWitness l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, hRatioAdd, hRatioSmul]) hn
    rw [← ih hp]
    refine (row_add_preserves_joint_and_sum h hG s hp hll' p (mixed_lift_box_add_prime_mul h hG (nondegenerate_fin_two_iff_pair hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, hRatioAdd, hRatioSmul, Matrix.updateRow_ne]

theorem generator_mixed_lift_family (g : LinearGroup p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    HasCommonFlatCone s fun l => point2 G (c l) (evenLinearForm (survives g l)) :=
  hasCommonFlatCone_of_indep (generator_forms_independent g s) fun i _ => point_to_model_spec h hG (generator_form_nondegenerate g i)

theorem generator_sum_eq_permuted_sum (g : LinearGroup p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    mixedLiftSum G g s d = coneSum Finset.univ fun α : Fin d => point2 G ((π α : ℕ) ∈ s) (evenLinearForm (survives g (π α))) := by
  have hfl : HasCommonFlatCone Finset.univ fun α : Fin d => point2 G ((α : ℕ) ∈ s) (evenLinearForm (survives g α)) :=
    hasCommonFlatCone_of_indep (independent_of_joint_nondegenerate (nondegenerate_generator_family g Fin.valEmbedding)) fun i _ => point_to_model_spec h hG (generator_form_nondegenerate g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [generator_sum_eq_mixed_lift_sum, hr, HasCommonFlatCone.map _ (generator_mixed_lift_family h hG g _ (· ∈ s))]
  have e := HasCommonFlatCone.map (s := Finset.univ)
    (u := fun α : Fin d => point2 G ((α : ℕ) ∈ s) (evenLinearForm (survives g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem generator_sum_eq_of_same_submodule {g g' : LinearGroup p j} {s s' : Finset ℕ} {d : ℕ} {baseSubmodule : Submodule (ZMod p) (CoordSpace p)}
    (ha : IsAdaptedBasis g s d baseSubmodule) (ha' : IsAdaptedBasis g' s' d baseSubmodule) : mixedLiftSum G g' s' d = mixedLiftSum G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := exists_matrix_coordinate_vectors ha ha'
  have hU := nondegenerate_generator_family g (Fin.valEmbedding (n := d))
  rw [generator_sum_eq_permuted_sum h hG g' s' π, generator_sum_eq_permuted_sum h hG g s (Equiv.refl _)]
  have key := mixed_sum_invariant_under_matrix h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (finsetBoxSum_congr fun α _ => ?_).trans (key.trans (finsetBoxSum_congr fun α _ => ?_))
  · rw [hfr α]; simp only [evenLinearForm, direct_sum_transpose_mul_form]; simp [point2, hπ α]
  · simp [point2]; congr

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d : ℕ}

include h hG

theorem submodule_value_eq_generator_sum {g : LinearGroup p j} {s} (ha : IsAdaptedBasis g s d baseSubmodule) : subspaceLiftSum G baseSubmodule d = mixedLiftSum G g s d := by
  rw [subspaceLiftSum, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact MixedLift.generator_sum_eq_of_same_submodule h hG ha
    (Exists.choose_spec (p := fun candidate : LinearGroup p j × Finset ℕ => IsAdaptedBasis candidate.1 candidate.2 d baseSubmodule) ⟨(g, s), ha⟩)

end AuxiliaryTheory.PrimeCoordinates
