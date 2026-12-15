/- Reading edition
Splits stacked tensors at one coordinate and compares a row tensor built from basis copies
with a copied symmetric tensor, bounding its value by a symmetric value plus π R log(n+1).
-/

module

public import P.Auxiliary.S.SymmetricTensorInterpolationBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateSplitting2

variable (F : Flat) {A B ι : Type}

open Classical in
theorem constant_block_loc_copy [Fintype ι] (E : Compatibility B) :
    (Compatibility.matrixBlock fun _ : ι => E).Loc (E.component2 Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.component2 (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.component2 (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (Compatibility.matrixBlock fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p =>
      if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = Compatibility.copyIndex (fun _ => E) i y :=
    (Compatibility.eq_copy_index_iff _).2 ⟨rfl, fun _ _ hj => ite_eq_right hj.symm, fun _ => ite_eq_left rfl⟩
  refine Compatibility.Loc.of_finite_expansion (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x' => ?_)
    (indicator_mem_of_local_forall (Compatibility.matrixBlock fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, Compatibility.matrix_block_tensor_expansion]) fun ω x y _ h => ?_
  · show ratIndicator _ * E.T ω.2 (fun l => x' (.inl l)) = _
    rw [← sum_indicator_eq_mul2 (fun l => x' (.inl l)) (E.T ω.2), mul_sum]
    refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
    refine (rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ⟨?_, ?_⟩))
    · rintro ⟨h, rfl⟩
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact h v
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · suffices φ x o = φ x' o by simp only [this, h o rfl]
    cases o with
    | none => exact h' (.inr none) rfl
    | some p =>
      show ite _ _ _ = ite _ _ _
      rw [h' (.inr (some p.2)) rfl, h' (.inl p.2) rfl]
  · rw [(rat_indicator_ne_zero_iff.1 h).trans (hφ _ _), Compatibility.upper_stack_copy_index (a := fun _ => E), Compatibility.upper_stack_shifted_step]

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) :=
  (ω i, fun p => ω (i.succAbove p))

theorem stack_maps_to_split_product {n : ℕ} (e : Fin (n + 1) → Compatibility A) (i : Fin (n + 1)) :
    (Compatibility.stack e).Reaches (((e i).mul (Compatibility.stack fun p => e (i.succAbove p))).comap2 (split i)) := by
  refine (Compatibility.Loc.of_weighted_pullback (e' := ((e i).mul (Compatibility.stack fun p => e (i.succAbove p))).comap2 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1)
    (const_mem_local_kernel_monoid 1) (fun ω z => ?_) fun _ z _ => ?_).commutant_bound_of_pow_sub ?_
  · rintro (v | p) x₁ x₂ h
    · exact h ⟨i, v⟩ rfl
    · exact h ⟨i.succAbove p.1, p.2⟩ rfl
  · rw [one_mul]
    exact Fin.prod_univ_succAbove _ i
  · refine ge_of_eq ((Compatibility.upper_stack_mul ..).trans ?_)
    rw [Compatibility.upper_stack_stack, Fin.sum_univ_succAbove _ i]
    exact congrArg _ (Compatibility.upper_stack_stack ..)
  · rintro ⟨j, v⟩
    cases j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : Compatibility A) (n : ℕ) (l : ℝ)

open Classical in
abbrev mapVector (i : Fin (n + 1)) : Compatibility (Fin (n + 1) → A) :=
  Compatibility.stack fun p => if p = i then Compatibility.basis2 A else c

abbrev splitProduct : Compatibility (A × (Fin n → A)) := (Compatibility.basis2 A).mul (Compatibility.stack fun _ : Fin n => c)

theorem column_maps_to_split_product (i : Fin (n + 1)) : (mapVector c n i).Reaches ((splitProduct c n).comap2 (split i)) := by
  classical
  simpa only [ite_true, i.succAbove_ne, ite_false] using
    stack_maps_to_split_product (fun p => if p = i then Compatibility.basis2 A else c) i

theorem exists_column_tensor_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (mapVector c n i).T ω ≠ 0 := by
  classical
  have h p : ∃ ω x, (if p = i then Compatibility.basis2 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact exists_identity_tensor_ne_zero.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2
    ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : WeightedTensor :=
  matrixPair l (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A) (mapVector c n) fun _ _ => 1

theorem row_tensor_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h := ((pair_mono (s := l) (Compatibility.identity_stack_eqv_identity fun _ : Fin (n + 1) => A).2 (Compatibility.Reaches.refl2 _)).trans
    (pair_reaches_matrix_pair_single_one (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A)
      (mapVector c n) () 0)).ne_zero_of_ne_zero
    (identity_diagonal_tensor_ne_zero l (exists_column_tensor_ne_zero c n hc 0))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [matrix_pair_tensor_apply] at hz
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul hz⟩

abbrev indexedSplitProduct : Compatibility (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((splitProduct c n).component2 Prod.snd Prod.fst fun o : Option (splitProduct c n).L =>
    o.elim 0 (splitProduct c n).d).comap2
    fun ω => (ω.1, split ω.1 ω.2)

abbrev splitRow : WeightedTensor := contract2 l (Compatibility.basis2 _) (indexedSplitProduct c n) fun β α => ratIndicator (β = α.2)

open Classical in
theorem unit_block_maps_to_unblocked [Fintype ι] [Fintype B] (t : Compatibility B) (U : Compatibility (ι × B)) :
    (contract2 l (Compatibility.matrixBlock fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).Reaches
      (contract2 l t U fun β α => ratIndicator (β = α.2)) := by
  rw [← kernel_pair_comap l (Compatibility.matrixBlock fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => ratIndicator (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (kernel_pair_forward_of_loc (Compatibility.matrix_block_comap_loc_component _ ()) (Compatibility.Loc.refl2 U) _).commutant_bound_of_pow_sub

theorem row_maps_to_shifted_split_row : (row c n l).Reaches
    ((splitRow c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  refine (matrix_pair_mono (fun _ => (Compatibility.identity_stack_eqv_identity fun _ : Fin (n + 1) => A).1) (column_maps_to_split_product c n) _).trans
    (WeightedTensor.Reaches.up ((kernel_pair_forward_of_loc (Compatibility.Loc.refl2 _) ?_ _).commutant_bound_of_pow_sub.trans (unit_block_maps_to_unblocked l _ _)) _)
  exact (constant_block_loc_copy (splitProduct c n)).comap2
    fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)

abbrev copiedSymmetricTensor : WeightedTensor :=
  (sym c (Compatibility.basis2 A) n l 0).diagonalColorTensor (M := Fin (n + 1)) (indexVertex c (Compatibility.basis2 A) n l 0)
  (fun i => i) (splitProduct c n).d

theorem split_row_maps_to_copied_sym : (splitRow c n l).Reaches (copiedSymmetricTensor c n l) := by
  let ψ (z : ∀ v, (splitRow c n l).X v) : ∀ v, (sym c (Compatibility.basis2 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine comparison_of_local_map (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_)
    fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (indexedSplitProduct c n).T α fun v => z (.inr v)
    have e : (splitRow c n l).T z = ∑ β, ∑ α, ratIndicator (β = α.2) * ratIndicator (top (ψ z) = β) * g α :=
      sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (identity_tensor_eq_indicator ..)
    rw [e, sum_comm, Fintype.sum_prod_type]
    simp only [mul_assoc, sum_indicator_eq_mul2, sum_indicator_eq_mul_rev]
    refine (Fintype.sum_eq_single _ fun j hj =>
      mul_eq_zero_of_left (rat_indicator_of_false fun h => hj (h none).symm) _).trans (Eq.symm ?_)
    refine (ite_eq_rat_indicator_mul _).trans (congrArg₂ (· * ·) (congrArg ratIndicator (propext ?_)) (sym_tensor_eq_product _))
    exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((kernel_pair_upper_stack ..).trans ((congrArg₂ (· + ·) (identity_weight_eq_zero _) (Compatibility.upper_stack_shifted_step ..)).trans
      ((zero_add _).trans ?_))).le
    refine (Compatibility.upper_stack_mul ..).trans ((congrArg _ (Compatibility.upper_stack_stack ..)).trans (Eq.symm ?_))
    exact (WeightedTensor.upper_stack_attach_copies ..).trans (sym_weight_eq_sum _)

variable {c} in
theorem row_value_le_sym_value [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.radius2 ≤ R) :
    (row c n l).eval3 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (Compatibility.basis2 A) n l 0).eval3 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.radius_nonneg.trans hR
  have h₁ := ((row_maps_to_shifted_split_row c n l).trans ((split_row_maps_to_copied_sym c n l).up _)).value_le F (row_tensor_ne_zero c n l hc)
  have h₂ := copy_value_le F (M := Fin (n + 1)) (sym c (Compatibility.basis2 A) n l 0)
    (sym_tensor_ne_zero n l 0 hc exists_identity_tensor_ne_zero)
    (indexVertex c (Compatibility.basis2 A) n l 0) (fun i => i) (splitProduct c n).d h0 fun
      | .inl _ => (dist_self _).trans_le h0
      | .inr ⟨_, v⟩ => (dist_zero_right _).trans_le ((c.norm_le_radius v).trans hR)
  rw [WeightedTensor.value_up, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
