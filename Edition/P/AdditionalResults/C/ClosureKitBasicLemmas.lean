/- Reading edition
Extracts from a bundle of closure hypotheses convenient lemmas about morphisms, sections,
connectives, quantifiers and term substitution for definable predicates over complex
sequence contexts.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.A.ArithmeticEncodingOfRecursionsAndCodes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Complexes.ClosureKit
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded

structure K : Prop where
  mor : MorphismClosure
  formula_closure_rules : FormulaClosure2
  sort_closure_properties : IndexTypeClosure
  num : PrimrecClosureProperties
abbrev U (Γ : EncodedContext) : EncodedContext := Γ.flattenMatrix fun _ => Unit
abbrev N (Γ : EncodedContext) : EncodedContext := Γ.finiteIndex fun _ => ℕ
variable {Γ Δ Θ : EncodedContext} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem is_formula_congr (h : IsFormula Γ P) (e : ∀ a, Q a ↔ P a) : IsFormula Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem congr3 (h : AdmissibleSubspaceSequence Γ F) (e : ∀ a, G a = F a) : AdmissibleSubspaceSequence Γ G := by rw [show G = F from funext e]; exact h
theorem isPrimrecSection_of_code {v : ∀ a, ι a} (h : Datum2 Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : Datum2 Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem coded_of_code_eq_zero (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : Datum2 Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem exists_formula_of_primrec_reindex (hL : Δ.L = Γ.L) (h : IsFormula Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, IsFormula Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.reindex2 P' g (fun _ n => n) h1 hg Primrec₂.right
theorem mixRows_two_mul (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n) = t n := by simp [interleave]
theorem interleave_two_mul_add_one2 (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [interleave, this]
theorem extend_cd_unit_zero (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem exp_neg_nat_le_one (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : EncodedContext) : HomogeneousSelfMap Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem morphism_index_fst (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst := (k.mor Γ ι).2.1
theorem morphism_vector_fst (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem morphism_unit_extension_fst (Γ : EncodedContext) : HomogeneousSelfMap Γ (U Γ) Sigma.fst := k.morphism_vector_fst Γ _
theorem coded_index_snd (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : Datum2 (Γ.finiteIndex ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem definable_vector_snd (Γ : EncodedContext) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : Vec2 (Γ.flattenMatrix ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem morphism_comp4 (h : HomogeneousSelfMap Γ Δ σ) {τ : Θ.α → Δ.α} (h' : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem morphism_sigma_mk_index (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] (h : HomogeneousSelfMap Γ Δ σ) {v : ∀ b, ι (σ b)} (hWitness : Datum2 Δ v) : HomogeneousSelfMap (Γ.finiteIndex ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v hWitness
theorem morphism_vector_lift (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] (h : HomogeneousSelfMap Γ Δ σ) : HomogeneousSelfMap (Γ.flattenMatrix ι) (Δ.flattenMatrix fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem is_formula_comp_morphism (h : HomogeneousSelfMap Γ Δ σ) (hP : IsFormula Γ P) : IsFormula Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem definable_comp_morphism (h : HomogeneousSelfMap Γ Δ σ) (hF : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem finite_family_comp_morphism (h : HomogeneousSelfMap Γ Δ σ) (t : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem coded_comp_morphism (h : HomogeneousSelfMap Γ Δ σ) {v : ∀ a, ι a} (hWitness : Datum2 Γ v) : Datum2 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v hWitness
theorem morphism_comp_index_fst (h : HomogeneousSelfMap Γ Δ σ) (μ : Δ.α → Type) [∀ a, NatCoded (μ a)] : HomogeneousSelfMap Γ (Δ.finiteIndex μ) fun z => σ z.1 := (k.morphism_comp4 h (k.morphism_index_fst Δ μ) :)
theorem morphism_comp_vector_fst (h : HomogeneousSelfMap Γ Δ σ) (μ : Δ.α → Type) [∀ a, NatCoded (μ a)] : HomogeneousSelfMap Γ (Δ.flattenMatrix μ) fun z => σ z.1 := (k.morphism_comp4 h (k.morphism_vector_fst Δ μ) :)
theorem definable_comp_sigma_mk {X : (Γ.finiteIndex ι).α → ℂ} (hx : AdmissibleSubspaceSequence (Γ.finiteIndex ι) X) (h : HomogeneousSelfMap Γ Δ σ) {v : ∀ b, ι (σ b)} (hWitness : Datum2 Δ v) : AdmissibleSubspaceSequence Δ fun b => X ⟨σ b, v b⟩ :=
  (k.definable_comp_morphism (k.morphism_sigma_mk_index ι h hWitness) hx :)
theorem definable_comp_index_lift {X : (Γ.finiteIndex ι).α → ℂ} (hx : AdmissibleSubspaceSequence (Γ.finiteIndex ι) X) (h : HomogeneousSelfMap Γ Δ σ) : AdmissibleSubspaceSequence (Δ.finiteIndex fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.definable_comp_sigma_mk hx (k.morphism_comp_index_fst h fun b => ι (σ b)) (k.coded_index_snd Δ fun b => ι (σ b)) :)
theorem is_formula_not (h : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := (k.formula_closure_rules.1 Γ P P h).1
theorem conj2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a := (k.formula_closure_rules.1 Γ P Q h).2 h'
theorem is_formula_imp (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a → Q a := is_formula_congr (k.is_formula_not (k.conj2 h (k.is_formula_not h'))) fun _ => by tauto
theorem isFormula_cases {R : Γ.α → Prop} (h : IsFormula Γ P) (h' : IsFormula Γ Q) (h'' : IsFormula Γ R) : IsFormula Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.conj2 (k.is_formula_imp h h') (k.is_formula_imp (k.is_formula_not h) h'') :)
theorem prob (h : IsPrimrecPredicate Γ P) : IsFormula Γ P := k.formula_closure_rules.2.1 Γ P h
theorem finite_family_unit (Γ : EncodedContext) : IsPrimrecBoundedIndex Γ fun _ => Unit := (k.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem finite_family_fin {n : Γ.α → ℕ} (hn : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) := (k.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem htPos2 (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a × κ a := (((k.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem pair2 {v : ∀ a, ι a} {w : ∀ a, κ a} (hWitness : Datum2 Γ v) (hw : Datum2 Γ w) : Datum2 Γ fun a => (v a, w a) :=
  ((k.sort_closure_properties Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨hWitness, hw⟩
theorem isPrimrecSection_prod {v : ∀ a, ι a × κ a} (hWitness : Datum2 Γ v) : (Datum2 Γ fun a => (v a).1) ∧ Datum2 Γ fun a => (v a).2 := ((k.sort_closure_properties Γ ι κ fun _ => 0).2.2.2.2.1 v).1 hWitness
theorem eq_of_dim_le {v w : ∀ a, ι a} (hWitness : Datum2 Γ v) (hw : Datum2 Γ w) : IsFormula Γ fun a => v a = w a :=
  k.prob (((k.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v hWitness).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem is_formula_forall_index {R : (Γ.finiteIndex ι).α → Prop} (h : IsFormula (Γ.finiteIndex ι) R) : IsFormula Γ fun a => ∀ i, R ⟨a, i⟩ := (k.formula_closure_rules.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem is_formula_forall_vector2 {R : (Γ.flattenMatrix ι).α → Prop} (h : IsFormula (Γ.flattenMatrix ι) R) : IsFormula Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.formula_closure_rules.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem sub2 {R : (Γ.flattenMatrix ι).α → Prop} (h : IsFormula (Γ.flattenMatrix ι) R) {X : (Γ.finiteIndex ι).α → ℂ} (hx : AdmissibleSubspaceSequence (Γ.finiteIndex ι) X) : IsFormula Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.formula_closure_rules.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem is_formula_subst_scalar {R : (U Γ).α → Prop} (h : IsFormula (U Γ) R) (hF : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.sub2 (k.finite_family_unit Γ) h (k.definable_comp_morphism (k.morphism_index_fst Γ fun _ => Unit) hF) :)
theorem definable_unit_coordinate (Γ : EncodedContext) : AdmissibleSubspaceSequence (U Γ) fun z => z.2 () :=
  (k.definable_comp_sigma_mk (k.definable_vector_snd Γ fun _ => Unit) (k.mid (U Γ)) (coded_of_code_eq_zero (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem definable_comp_unit_extension_fst (h : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence (U Γ) fun z => F z.1 := (k.definable_comp_morphism (k.morphism_unit_extension_fst Γ) h :)
theorem eq (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) : IsFormula Γ fun a => F a = G a := (k.is_formula_subst_scalar (R := fun z => z.2 () = G z.1) hG hF :)
theorem isTerm_eval_vector [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) {E : (Γ.flattenMatrix ι).α → ℂ} (hE : AdmissibleSubspaceSequence (Γ.flattenMatrix ι) E) {X : (Γ.finiteIndex ι).α → ℂ} (hx : AdmissibleSubspaceSequence (Γ.finiteIndex ι) X) :
    AdmissibleSubspaceSequence Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.sub2 (k.finite_family_comp_morphism (k.morphism_unit_extension_fst Γ) t) (k.eq (k.definable_comp_morphism (k.morphism_vector_fst (U Γ) fun z => ι z.1) (k.definable_unit_coordinate Γ)) (k.definable_comp_morphism (k.morphism_vector_lift ι (k.morphism_unit_extension_fst Γ)) hE)) (k.definable_comp_index_lift hx (k.morphism_unit_extension_fst Γ)) :)
theorem isTerm_subst_index (κ : Γ.α → Type) [∀ a, NatCoded (κ a)] [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) {φ : ((Γ.flattenMatrix ι).finiteIndex fun z => κ z.1).α → ℂ}
    (hφ : AdmissibleSubspaceSequence ((Γ.flattenMatrix ι).finiteIndex fun z => κ z.1) φ) (h : HomogeneousSelfMap Γ Δ σ) {Y : (Δ.finiteIndex fun b => ι (σ b)).α → ℂ} (hY : AdmissibleSubspaceSequence (Δ.finiteIndex fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : Datum2 Δ i) : AdmissibleSubspaceSequence Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.isTerm_eval_vector (k.finite_family_comp_morphism h t) (k.definable_comp_sigma_mk hφ (k.morphism_vector_lift ι h) (k.coded_comp_morphism (k.morphism_vector_fst Δ fun b => ι (σ b)) hi)) hY :)
end K
end Complexes.ClosureKit
