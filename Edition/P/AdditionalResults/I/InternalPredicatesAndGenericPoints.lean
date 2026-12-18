/- Reading edition
Defines internal functions and predicates on ultrapower tuples and uses countable
saturation to construct normalized points in general position over countable intermediate
fields.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.G.GeneralPositionAndEvaluationDeterminants
import P.AdditionalResults.O.OrbitHeightsInUltraproducts
set_option autoImplicit false

namespace DerivationHeights.SmallAdjointValuesOnOrbit
open MvPolynomial Filter BoundContext ArithmeticBackground Matrix
noncomputable section
variable {σ : InfiniteDepthScaling} {T ι : Type}

def ultraMk (x : σ.I → T → Qbar) (t : T) : σ.Q := ((fun i => x i t : σ.I → Qbar) : σ.Q)
def IsUltraDefinable (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → Qbar) → Prop, ∀ x, S (ultraMk x) ↔ ∀ᶠ i in σ.U, c i (x i)
def hShift8 (σ : InfiniteDepthScaling) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → Qbar) → Qbar, ∀ x, f (ultraMk x) = ((fun i => g i (x i) : σ.I → Qbar) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.coe_rep c).symm⟩
theorem coordinate_mem_internalFunctions (t : T) : (fun x => x t) ∈ hShift8 σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem aeval_mem_internalFunctions (h : ∀ j, (fun x => y x j) ∈ hShift8 σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ hShift8 σ T :=
  (congrArg (· ∈ hShift8 σ T) (funext fun x => algHom_aeval3 (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (hShift8 σ T).algebraMap_mem _) h)
theorem det_mem_internalFunctions [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ hShift8 σ T) :
    (fun x => (A x).det) ∈ hShift8 σ T :=
  (congrArg (· ∈ hShift8 σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (hShift8 σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : hShift8 σ T)).det.2
theorem internal_eventually_of_finite_coords [Finite ι] (h : ∀ j, (fun x => y x j) ∈ hShift8 σ T) (R : σ.I → (ι → Qbar) → Prop) :
    IsUltraDefinable fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.eventually_rep_eq_of_eq_coe (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem internal_eq_zero {f : (T → σ.Q) → σ.Q} (h : f ∈ hShift8 σ T) : IsUltraDefinable fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem IsUltraDefinable.not3 (h : IsUltraDefinable S) : IsUltraDefinable fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem IsUltraDefinable.and9 (h : IsUltraDefinable S) (h' : IsUltraDefinable S') : IsUltraDefinable fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem IsUltraDefinable.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, IsUltraDefinable (S j)) : IsUltraDefinable fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem internal_mem_frame_points (D : FrameReduction σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ hShift8 σ T) : IsUltraDefinable fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg IsUltraDefinable (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((IsUltraDefinable.all fun j => internal_eq_zero (h j)).not3.and9 ((IsUltraDefinable.all fun g : s => internal_eq_zero (aeval_mem_internalFunctions h g.1)).and9
      ((IsUltraDefinable.all fun j => internal_eventually_of_finite_coords h fun _ u => ∃ q : ℚ, u j = q).and9 (internal_eventually_of_finite_coords h fun i u => ∃ (m n : ℕ) (c : Qbar), m < n ∧
        (map_mem2 (D.f i))^[n] u = c • (map_mem2 (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem exists_of_finitely_satisfiable (sat : CountableSaturation) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, IsUltraDefinable (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = ultraMk fun i t => σ.rep (x t) i from funext fun t => (σ.coe_rep _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨ultraMk t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem torusConjugate_eq_zero_of_pairwise [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.indicatorWeight ![v i, v j] = 0) : σ.indicatorWeight v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.ultralimit_height_const 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.indicatorWeight b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.ultralimit_height_const _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, base_specialization, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.height_smul_of_ne_zero2 _ (inv_ne_zero (z o)), σ.ultralimit_height_outer_mul (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), base_specialization, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, base_specialization, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.ultraHeight_le_of_coords_subset (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq base_specialization)
theorem countable_intermediateField_adjoin {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (boundedProjectorRealization_holds : ValuationCancellation) {D : TaggedIndex σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem X_zero_not_mem : X 0 ∉ D.I := fun h => X_ne_zero _ (D.linearlyNormal_preserved.1 _ h (isHomogeneous_X _ _))
theorem GeneralPosition2.coord_zero_ne_zero (g : GeneralPosition2 D.I K x) : x 0 ≠ 0 := fun e => X_zero_not_mem (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem GeneralPosition2.smul (g : GeneralPosition2 D.I K x) {c : σ.Q} (z : c ≠ 0) : GeneralPosition2 D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((aeval_smul_of_isHomogeneous25 b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include boundedProjectorRealization_holds
theorem norm2 (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (boundedProjectorRealization_holds σ D.toFrameReduction).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.eventually_rep_inv (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem exists_generalPosition_point (sat : CountableSaturation) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, GeneralPosition2 D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (FinSuccPolynomial D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : FinSuccPolynomial D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact X_zero_not_mem⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := exists_of_finitely_satisfiable sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (internal_mem_frame_points D.toFrameReduction coordinate_mem_internalFunctions).and9 (internal_eq_zero (aeval_mem_internalFunctions coordinate_mem_internalFunctions _)).not3) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : GeneralPosition2 D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, norm2 boundedProjectorRealization_holds (q o).1 g.coord_zero_ne_zero, g.smul (inv_ne_zero g.coord_zero_ne_zero), inv_mul_cancel₀ g.coord_zero_ne_zero⟩
theorem chain_of_normal (sat : CountableSaturation) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, FieldInequalityAt D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := countable_intermediateField_adjoin (Set.countable_range _)
  choose g g1 g2 hComp10 using fun s : {s : Set σ.Q // s.Countable} => @exists_generalPosition_point σ boundedProjectorRealization_holds D sat (IntermediateField.adjoin D.E s.1) (countable_intermediateField_adjoin s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, hComp10 _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem imported_height_final_tail {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : FieldInequalityAt D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ FieldInequalityAt D.I K 0 n (c • map_mem2 D.F x) ∧ c • map_mem2 D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := boundedProjectorRealization_holds σ D.toFrameReduction
  obtain ⟨t, G, b⟩ := b D.E D.coefficientDescent_holds
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ coefficientSubring _ K := fun K j => mem_coeff_ring_iff.2 fun α => K.algebraMap_mem ⟨_, D.coefficientDescent_holds.1 j α⟩
  have g : GeneralPosition2 D.I (K n) (map_mem2 D.F x) := fun H u e v w => hermitianDomain2 D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (bind_mem_coeff_ring u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.diagonal_equalizer_stable x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := norm2 boundedProjectorRealization_holds p (g.smul c0).coord_zero_ne_zero
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.coord_zero_ne_zero, ⟨g.smul (inv_ne_zero g.coord_zero_ne_zero), q.2.1, inv_mul_cancel₀ g.coord_zero_ne_zero, fun j =>
    mul_mem (inv_mem (aeval_mem_of_coeffs_mem2 (f _ 0) h.2.2.2)) (aeval_mem_of_coeffs_mem2 (f _ j) h.2.2.2)⟩, q⟩
end
end DerivationHeights.SmallAdjointValuesOnOrbit
