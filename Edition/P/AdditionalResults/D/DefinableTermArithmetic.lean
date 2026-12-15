/- Reading edition
Combines morphism, formula, index and numerical closure to show definable complex terms
are closed under addition, multiplication, powers, conditionals, recursion, finite sums
and products, and integer casts.
-/

import P.AdditionalResults.C.ClosureKitBasicLemmas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Complexes.ClosureKit
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded
variable {Γ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem unit_extension_arr_one (Γ : EncodedContext) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (interleave_two_mul_add_one2 (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (extend_cd_unit_zero z.2)
theorem unit_extension_arr_three (Γ : EncodedContext) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (interleave_two_mul_add_one2 (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (exp_neg_nat_le_one z.2)
theorem unit_extension_arr_two_mul (Γ : EncodedContext) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := mixRows_two_mul (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem reindexed_add_iff (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem isFormula_ternary (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) (hH : AdmissibleSubspaceSequence Γ H) :
    IsFormula Γ fun a => R (F a) (G a) (H a) := by
  have h : IsFormula (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.reindex2 _ id _ hR .id primrec_succ_add_div_two, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := unit_extension_arr_one (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (unit_extension_arr_two_mul (U (U Γ)) z 1).trans (unit_extension_arr_one (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (unit_extension_arr_two_mul (U (U Γ)) z 2).trans ((unit_extension_arr_two_mul (U Γ) z.1 1).trans (unit_extension_arr_one Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.is_formula_subst_scalar (k.is_formula_subst_scalar (k.is_formula_subst_scalar h (k.definable_comp_unit_extension_fst (k.definable_comp_unit_extension_fst hF))) (k.definable_comp_unit_extension_fst hG)) hH :)
theorem is_formula_eq_add (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) (hH : AdmissibleSubspaceSequence Γ H) : IsFormula Γ fun a => F a = G a + H a := (k.isFormula_ternary (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem slotIndex (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) (hH : AdmissibleSubspaceSequence Γ H) : IsFormula Γ fun a => F a = G a * H a := (k.isFormula_ternary (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a + G a := (k.is_formula_eq_add (k.definable_unit_coordinate Γ) (k.definable_comp_unit_extension_fst hF) (k.definable_comp_unit_extension_fst hG) :)
theorem mul (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a * G a := (k.slotIndex (k.definable_unit_coordinate Γ) (k.definable_comp_unit_extension_fst hF) (k.definable_comp_unit_extension_fst hG) :)
theorem definable_sub2 (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a - G a :=
  is_formula_congr (k.is_formula_eq_add (k.definable_comp_unit_extension_fst hF) (k.definable_unit_coordinate Γ) (k.definable_comp_unit_extension_fst hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem definable_zero3 (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 0 := is_formula_congr (k.is_formula_eq_add (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ)) fun _ => left_eq_add.symm
theorem definable_one3 (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 1 :=
  is_formula_congr (k.conj2 (k.slotIndex (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ)) (k.is_formula_not (k.is_formula_eq_add (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ) (k.definable_unit_coordinate Γ)))) fun _ => eq_one_iff_idempotent_ne_double _
theorem definable_ite2 [DecidablePred P] (h : IsFormula Γ P) (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => if P a then F a else G a :=
  is_formula_congr (k.isFormula_cases (k.is_formula_comp_morphism (k.morphism_unit_extension_fst Γ) h) (k.eq (k.definable_unit_coordinate Γ) (k.definable_comp_unit_extension_fst hF)) (k.eq (k.definable_unit_coordinate Γ) (k.definable_comp_unit_extension_fst hG))) fun _ => eq_ite_iff_imp_and_not_imp _ _ _
theorem definable_arr (hn : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.reindex2 _ id _ Γ.L.add .id (primrec_ite_one_two_mul_succ hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (unit_extension_arr_two_mul Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (reindexed_add_iff ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [unit_extension_arr_one, e1, unit_extension_arr_three, add_zero]

theorem isTerm_vector_recursion [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) (hn : bigN Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : AdmissibleSubspaceSequence (Γ.finiteIndex ι) fun z => s z.1 0 z.2)
    (hψ : AdmissibleSubspaceSequence (((N Γ).flattenMatrix fun z => ι z.1).finiteIndex fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : AdmissibleSubspaceSequence (Γ.finiteIndex ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : bigN Γ fun a => n a + 1 := isPrimrecSection_of_code hn _ .succ fun _ => rfl
  have auxAction := k.htPos2 (k.finite_family_fin n1) t
  have modAction := k.morphism_vector_fst Γ fun a => Fin (n a + 1) × ι a
  have vA := k.definable_vector_snd Γ fun a => Fin (n a + 1) × ι a
  have init : IsFormula (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.coded_index_snd (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : Datum2 ((Γ.flattenMatrix fun a => Fin (n a + 1) × ι a).finiteIndex fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := coded_of_code_eq_zero _ fun _ => rfl
    exact (k.is_formula_forall_index (k.finite_family_comp_morphism modAction t) (k.eq (k.definable_comp_sigma_mk vA (k.morphism_index_fst (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.pair2 e d)) (k.definable_comp_index_lift h0 modAction)) :)
  have step : IsFormula (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have restrictAction := k.morphism_index_fst (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.isPrimrecSection_prod (k.coded_index_snd (Γ.flattenMatrix fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := isPrimrecSection_of_code d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := isPrimrecSection_of_code d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have idMap := isPrimrecSection_of_code d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have nestedAction := k.morphism_index_fst ((Γ.flattenMatrix fun a => Fin (n a + 1) × ι a).finiteIndex fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.definable_comp_sigma_mk vA (k.morphism_comp4 restrictAction nestedAction)
      (k.pair2 (k.coded_comp_morphism nestedAction e2) (k.coded_index_snd ((Γ.flattenMatrix fun a => Fin (n a + 1) × ι a).finiteIndex fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.isTerm_subst_index (Γ := N Γ) (fun z => ι z.1) (k.finite_family_comp_morphism (k.morphism_index_fst Γ fun _ => ℕ) t) hψ (k.morphism_sigma_mk_index (fun _ => ℕ) (k.morphism_comp4 modAction restrictAction) idMap) Y d2
    exact (k.is_formula_forall_index (k.finite_family_comp_morphism modAction (k.htPos2 (k.finite_family_fin hn) t)) (k.eq (k.definable_comp_sigma_mk vA restrictAction (k.pair2 e1 d2)) Z) :)
  have m0 := k.morphism_comp_vector_fst (k.morphism_index_fst Γ ι) fun _ => Unit
  have m1 := k.morphism_vector_lift (fun a => Fin (n a + 1) × ι a) m0
  have unitAction := k.morphism_vector_fst (U (Γ.finiteIndex ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := isPrimrecSection_of_code (k.coded_comp_morphism (k.morphism_comp4 m0 unitAction) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.coded_comp_morphism (k.morphism_comp4 (k.morphism_unit_extension_fst (Γ.finiteIndex ι)) unitAction) (k.coded_index_snd Γ ι)
  have A := k.is_formula_forall_vector2 (k.finite_family_comp_morphism m0 auxAction) (k.is_formula_imp (k.is_formula_comp_morphism m1 (k.conj2 init step)) (k.eq (k.definable_comp_morphism unitAction (k.definable_unit_coordinate (Γ.finiteIndex ι))) (k.definable_comp_sigma_mk vA m1 (k.pair2 e1 e2))))
  exact is_formula_congr A fun z => eq_recursion_iff_forall_trace (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem isTerm_recursion (hn : bigN Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : AdmissibleSubspaceSequence Γ fun a => s a 0)
    (hψ : AdmissibleSubspaceSequence (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : AdmissibleSubspaceSequence Γ fun a => s a (n a) :=
  (k.definable_comp_sigma_mk (k.isTerm_vector_recursion (k.finite_family_unit Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.definable_comp_morphism (k.morphism_index_fst Γ fun _ => Unit) h0 :)
    (k.definable_comp_morphism (k.morphism_index_fst (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (coded_of_code_eq_zero (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : AdmissibleSubspaceSequence Γ F) (hn : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => F a ^ n a :=
  k.isTerm_recursion hn (fun a m => F a ^ m) (fun a _ u => u * F a) (congr3 (k.definable_one3 Γ) fun _ => pow_zero _)
    (k.mul (k.definable_unit_coordinate (N Γ)) (k.definable_comp_unit_extension_fst (k.definable_comp_morphism (k.morphism_index_fst Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem definable_nat_cast (hn : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => (n a : ℂ) :=
  k.isTerm_recursion hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (congr3 (k.definable_zero3 Γ) fun _ => Nat.cast_zero)
    (k.add (k.definable_unit_coordinate (N Γ)) (k.definable_one3 (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : Datum2 Γ z) : AdmissibleSubspaceSequence Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.definable_ite2 (k.eq_of_dim_le h (k.num.1 Γ _ _ a a).2.2.1) (k.definable_nat_cast a) (k.definable_sub2 (k.definable_zero3 Γ) (k.definable_nat_cast a))
  exact congr3 b fun a => int_cast_eq_ite_nat_abs (z a)
section
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) {x : ∀ a, ι a → ℂ} (hx : Vec2 Γ x)
include t hx
theorem ext (c : ℂ) (hc : AdmissibleSubspaceSequence (U (N Γ)) fun _ => c) : AdmissibleSubspaceSequence (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.morphism_comp_vector_fst (k.morphism_index_fst Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.morphism_index_fst (U (N Γ)) fun z => ι z.1.1
  have e1 := isPrimrecSection_of_code (k.coded_index_snd (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.eq_of_dim_le e1 (k.coded_comp_morphism (k.morphism_comp4 (k.morphism_unit_extension_fst (N Γ)) m1) (k.coded_index_snd Γ fun _ => ℕ))
  have A := k.conj2 (k.is_formula_forall_index (k.finite_family_comp_morphism m0 t) (k.is_formula_imp e (k.eq (k.definable_comp_morphism m1 (k.definable_unit_coordinate (N Γ))) (k.definable_comp_index_lift hx m0))))
    (k.is_formula_imp (k.is_formula_forall_index (k.finite_family_comp_morphism m0 t) (k.is_formula_not e)) (k.eq (k.definable_unit_coordinate (N Γ)) hc))
  exact is_formula_congr A fun z => eq_extend_iff inj (x z.1.1) c (z.2 ()) z.1.2
theorem definable_sum2 : AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.isTerm_recursion (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (congr3 (k.definable_zero3 Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.definable_unit_coordinate (N Γ)) (k.definable_comp_unit_extension_fst (k.ext t hx 0 (k.definable_zero3 _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact congr3 A fun a => sum_ext inj (x a) (h a).1
theorem definable_prod2 : AdmissibleSubspaceSequence Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.isTerm_recursion (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (congr3 (k.definable_one3 Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.definable_unit_coordinate (N Γ)) (k.definable_comp_unit_extension_fst (k.ext t hx 1 (k.definable_one3 _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact congr3 A fun a => prod_ext inj (x a) (h a).1
theorem definable_vector_iterate {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : Vec2 (Γ.flattenMatrix ι) fun z => φ z.1 z.2) (hn : bigN Γ n) : Vec2 Γ fun a => (φ a)^[n a] (x a) :=
  (k.isTerm_vector_recursion t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.definable_comp_index_lift hφ (k.morphism_vector_lift ι (k.morphism_index_fst Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : Vec2 Γ x) : Vec2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := exists_formula_of_primrec_reindex (Γ := U (Γ.finiteIndex ι)) (Δ := U (Γ.finiteIndex fun a => Option (ι a))) rfl hx pp
  have p : IsFormula (U (Γ.finiteIndex fun a => Option (ι a))) fun b => ((U (Γ.finiteIndex fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.prob ⟨fun k => k.unpair.2 = 0, primrec_pred_unpair_snd_eq_zero, fun _ => Iff.rfl⟩
  have A := k.isFormula_cases p (k.eq (k.definable_unit_coordinate (Γ.finiteIndex fun a => Option (ι a))) (k.definable_one3 _)) r1
  refine is_formula_congr A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact iff_imp_and_not_imp_of_pos (unpair_snd_eq_zero (c := Γ.enc a) rfl) Iff.rfl
  · have e := unpair_of_pair_succ (c := Γ.enc a) (n := cd i) rfl
    exact iff_imp_and_not_imp_of_neg e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem isDefinableVector_sumElim {x : ∀ a, ι a → ℂ} (hx : Vec2 Γ x) {y : ∀ a, κ a → ℂ} (hy : Vec2 Γ y) : Vec2 Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := exists_formula_of_primrec_reindex (Γ := U (Γ.finiteIndex ι)) (Δ := U (Γ.finiteIndex fun a => ι a ⊕ κ a)) rfl hx primrec_pair_unpair_fst_snd_div_two
  obtain ⟨S, s1, s2⟩ := exists_formula_of_primrec_reindex (Γ := U (Γ.finiteIndex κ)) (Δ := U (Γ.finiteIndex fun a => ι a ⊕ κ a)) rfl hy primrec_pair_unpair_fst_snd_div_two
  have p : IsFormula (U (Γ.finiteIndex fun a => ι a ⊕ κ a)) fun b => ((U (Γ.finiteIndex fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.prob ⟨fun k => k.unpair.2 % 2 = 0, primrec_pred_unpair_snd_even, fun _ => Iff.rfl⟩
  have A := k.isFormula_cases p r1 s1
  refine is_formula_congr A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := unpair_of_pair_even (c := Γ.enc a) (n := cd i) rfl
    exact iff_imp_and_not_imp_of_pos e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := unpair_of_pair_odd (c := Γ.enc a) (n := cd i) rfl
    exact iff_imp_and_not_imp_of_neg e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem termClosure_of_core (mor : Complexes.FirstOrder3.MorphismClosure) (formula_closure_rules : Complexes.FirstOrder3.FormulaClosure2) (sort_closure_properties : Complexes.FirstOrder3.IndexTypeClosure) (num : Complexes.FirstOrder3.PrimrecClosureProperties) : Complexes.FirstOrder3.TermClosure := by
  have k : K := ⟨mor, formula_closure_rules, sort_closure_properties, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.definable_sub2 hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.definable_ite2 hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.definable_arr h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.definable_sum2 t hx, k.definable_prod2 t hx, k.opt hx, fun κ _ y hy => k.isDefinableVector_sumElim hx hy, fun F hF => (k.isTerm_eval_vector t hF hx :), fun φ n hφ hn => k.definable_vector_iterate t hx hφ hn⟩
end Complexes.ClosureKit
