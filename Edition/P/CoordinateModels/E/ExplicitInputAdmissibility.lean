/- Reading edition
Proves that explicit constant-lift inputs have small logarithmic heights and are
admissible. The listed distance terms vanish modulo primes, while a coprimality condition
bounds the final term below.
-/

module
public import P.CoordinateModels.A.AbcCounterexampleFactorizationDepths
import P.CoordinateModels.A.AbcConstraintAtomBoundsAndReductions

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

variable {R : GrowthScale} {δ : ℝ} {a b c : ℕ → ℕ} (h : errorSubspace R δ a b c) {k : EstimateParameters} (hk : k.ValidParams)
  (ha : (Place2.fin a).depth R < k.alpha) (F : PowerFactorization R k.r₀ a b c)

private def isLogHeightBelow (R : GrowthScale) (t : ℝ≥0) (u : IntegerSequence) : Prop :=
  R.ExpBounded u ∧ R.budget (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem zero_logHeight_below {t : ℝ≥0} (ht : 0 < t) : isLogHeightBelow R t 0 := by
  simpa [isLogHeightBelow] using admissible_of_int_coords R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem constantLift_below_of_depth_lt {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (Place2.fin u).depth R < t) :
    isLogHeightBelow R t (constantLift u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.depth_bounds_of_le_c hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem constantLift_below_of_half_lt {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    isLogHeightBelow R t (constantLift u) :=
  constantLift_below_of_depth_lt h hu ((h.depth_bounds_of_le_c hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem triple_entries_pos_le (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem both_sequences_pos_and_le_c (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨hWitness, hc⟩ := triple_entries_pos_le h (F.v f) i
    rw [F.eq f i] at hWitness hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left hWitness
    have hu := Nat.pos_of_mul_pos_right hWitness
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem is_admissible_extension_of_slot_bounds {k : EstimateParameters} {x : CoordinateFamily IntegerSequence} (h₀ : isLogHeightBelow R k.alpha (x 0)) (h₁ : isLogHeightBelow R k.exponent9 (x 1))
    (h₂ : isLogHeightBelow R k.alpha (x 2)) (h₃ : isLogHeightBelow R k.exponent9 (x 3)) (h₄ : isLogHeightBelow R 1 (x 4)) (h₅ : isLogHeightBelow R 1 (x 5))
    (h₆ : isLogHeightBelow R (3 / 2) (x 6)) : IsAdmissibleExtension R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem all_inputs_admissible : IsAdmissibleExtension R k.τ (z₁ a b) ∧ IsAdmissibleExtension R k.τ (z₂ a b) ∧ (∀ f, IsAdmissibleExtension R k.τ (alternatingTailWittFamily a b (F.u f) (F.u' f))) ∧
    ∀ v, IsAdmissibleExtension R k.τ (repeatedPairWittFamily a b (![a, b, c] v)) := by
  have hA : isLogHeightBelow R k.alpha (constantLift a) := constantLift_below_of_depth_lt h (triple_entries_pos_le h 0) ha
  have hB : isLogHeightBelow R k.exponent9 (constantLift b) := constantLift_below_of_half_lt h (triple_entries_pos_le h 1) hk.exponent9.1
  have hb : 0 < k.exponent9 := lt_trans (by norm_num) hk.exponent9.1
  refine ⟨is_admissible_extension_of_slot_bounds hA hB (zero_logHeight_below hk.alpha.1) (zero_logHeight_below hb) (zero_logHeight_below one_pos) (zero_logHeight_below one_pos)
      (zero_logHeight_below (by norm_num)), is_admissible_extension_of_slot_bounds hA hB hA hB (zero_logHeight_below one_pos) (zero_logHeight_below one_pos)
      (zero_logHeight_below (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := both_sequences_pos_and_le_c h F f
    exact is_admissible_extension_of_slot_bounds hA hB (zero_logHeight_below hk.alpha.1) (zero_logHeight_below hb) (constantLift_below_of_half_lt h hu (by norm_num))
      (constantLift_below_of_half_lt h hu' (by norm_num)) (constantLift_below_of_half_lt h hu (by norm_num))
  · exact is_admissible_extension_of_slot_bounds hA hB hA hB (zero_logHeight_below one_pos) (zero_logHeight_below one_pos)
      (constantLift_below_of_half_lt h (triple_entries_pos_le h v) (by norm_num))

private theorem everyAtom_sup_iff {α : Type} {q : α → Prop} {x y : LatticeExpression α} : (x ⊔ y).everyAtom q ↔ x.everyAtom q ∧ y.everyAtom q := Iff.rfl

private theorem forall_mem_inputs_of_parts {P : ConstraintPair (CoordinateFamily IntegerSequence) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.factorConstraints F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.termConstraints a b c v, P q) : ∀ q ∈ k.auxiliaryConstraintPairs F, P q := by
  intro q hq
  simp only [EstimateParameters.auxiliaryConstraintPairs, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem every_atom_within_bounds_and_admissible : ∀ q ∈ k.mainConstraintPair a b :: k.auxiliaryConstraintPairs F,
    (q.1.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R k.τ) ∧ q.2.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R k.τ := by
  obtain ⟨h₁, h₂, hf, hWitness⟩ := all_inputs_admissible h hk ha F
  have hθ := hk.θ.le
  have hDecay : ∀ {z T θ}, IsAdmissibleExtension R k.τ z → T.Nonempty → 0 ≤ θ →
      (LatticeExpression.atom (Constraint.t z T θ)).everyAtom fun x : Constraint (CoordinateFamily IntegerSequence) => x.withinBounds ∧ x.IsAdmissibleExtension R k.τ :=
    fun hz hT hθ => (LatticeExpression.everyAtom_atom _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : LatticeExpression (Constraint (CoordinateFamily IntegerSequence))).everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R k.τ :=
    (LatticeExpression.everyAtom_atom _ _).2 ⟨EstimateParameters.tailConstraint_withinBounds hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨hDecay h₂ hU hθ, hk.up_everyAtom_admissible R hk.k2_everyAtom_withinBounds⟩, forall_mem_inputs_of_parts F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [EstimateParameters.factorConstraints, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨hDecay h₁ one_nonempty (by linarith), everyAtom_sup_iff.2 ⟨hDecay (hf f) one_nonempty (by linarith), hH⟩⟩
    · exact ⟨hDecay (hf f) one_nonempty (by linarith), hk.up_everyAtom_admissible R (hk.a_everyAtom_withinBounds _ _)⟩
    · exact ⟨hDecay (hf f) one_nonempty (by linarith), hDecay (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [EstimateParameters.termConstraints, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hDecay h₂ hU hθ, everyAtom_sup_iff.2 ⟨hDecay (hWitness v) hU (by linarith), hH⟩⟩
    · exact ⟨hDecay (hWitness v) hU (by linarith), everyAtom_sup_iff.2 ⟨hDecay h₁ one_nonempty (by linarith), hH⟩⟩
    · exact ⟨hDecay (hWitness v) hU (by linarith), hk.up_everyAtom_admissible R (hk.d_everyAtom_withinBounds v)⟩
    · exact ⟨hDecay (hWitness v) hU (by linarith), hDecay (hWitness v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : ExpressionDistance} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.DistanceBounds D p N) (i : ℕ)

include h hk hF in
private theorem distance_zero_of_family_pair (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.factorConstraints F f,
    D p k.n N (q.1.map (Constraint.map (upper_companion i _))) (q.2.map (Constraint.map (upper_companion i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [EstimateParameters.factorConstraints, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.hFamilyMono _ _ one2 one2 _ subset_rfl
      (fun l _ hl => by simp only [upper_companion, z1_eq_factorCoords_low a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (upper_companion i _ (alternatingTailWittFamily a b (F.u f) (F.u' f))) one2 (3 * k.θ + k.θ)))
      ((up IntegerSequence (k.a (F.v f) (F.e f))).map (Constraint.map (upper_companion i _))) = 0
    rw [up_map_reduce_eq, reduce_factorCoords_eq_sig i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.hTypeZero (F.v f, F.e f) (EstimateParameters.mem_types_of_bounds (F.he f) hf) _
  · exact hF.free _ _ {6} one2 _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem distance_zero_of_triple_pair (v : Fin 3) : ∀ q ∈ k.termConstraints a b c v,
    D p k.n N (q.1.map (Constraint.map (upper_companion i _))) (q.2.map (Constraint.map (upper_companion i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [EstimateParameters.termConstraints, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.hFamilyMono _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [upper_companion, z2_eq_augmentedCoords_low a b (![a, b, c] v) hl]) hθ
  · exact hF.hFamilyMono _ _ one2 _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [upper_companion, augmentedCoords_eq_z1_on_support a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (upper_companion i _ (repeatedPairWittFamily a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up IntegerSequence (k.d v)).map (Constraint.map (upper_companion i _))) = 0
    rw [up_map_reduce_eq, reduce_augmentedCoords_eq i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.hVertZero v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem distance_zero_on_inputs : ∀ q ∈ k.auxiliaryConstraintPairs F,
    D p k.n N (q.1.map (Constraint.map (upper_companion i _))) (q.2.map (Constraint.map (upper_companion i _))) = 0 :=
  forall_mem_inputs_of_parts F (fun f hf => distance_zero_of_family_pair h hk F hF i f hf) (fun v => distance_zero_of_triple_pair h hk hF i v)

private theorem is_unit_zmod_pow_of_not_dvd {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem threshold_le_distance_of_coprime (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.twistedBlock ≤
    D p k.n N ((k.mainConstraintPair a b).1.map (Constraint.map (upper_companion i _))) ((k.mainConstraintPair a b).2.map (Constraint.map (upper_companion i _))) := by
  show k.twistedBlock ≤ D p k.n N (.atom (.t (upper_companion i _ (z₂ a b)) Finset.univ k.θ)) ((up IntegerSequence k.k₂).map (Constraint.map (upper_companion i _)))
  rw [up_map_reduce_eq, reduce_z2]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.hUnitAdd _ _ (is_unit_zmod_pow_of_not_dvd hb k.n) (hab ▸ is_unit_zmod_pow_of_not_dvd hc k.n)

end AuxiliaryTheory.CoordinateModels
