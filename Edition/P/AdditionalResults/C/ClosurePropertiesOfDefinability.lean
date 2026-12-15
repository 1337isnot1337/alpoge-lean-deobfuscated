/- Reading edition
Proves that term and formula definability over families of fields are closed under
arithmetic, bounded and finite sums or products, logical connectives, finite quantifiers,
substitution, and cardinality bounds.
-/

import P.AdditionalResults.A.AlgebraicIntegerEnumerationAndFormulas

set_option linter.unusedSectionVars false

namespace Computable2

open Computable2.K MvPolynomial

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem IsUniformlyComputable2.coord3 (k : ι) : IsUniformlyComputable2 e fun (_ : A) _ x => x k :=
  fun n => ExplicitRepresentation.coord3 (Computable.const (n k))

theorem IsUniformlyComputable2.congr7 (h : IsUniformlyComputable2 e F) (k : ∀ a i v, F a i v = G a i v) : IsUniformlyComputable2 e G :=
  fun n => (h n).congr7 fun _ _ _ => k _ _ _

theorem IsUniformlyComputable2.comp (h : IsUniformlyComputable2 e F) {g : B → A} (hg : Computable g) : IsUniformlyComputable2 e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem IsUniformlyComputable2.algebraMap_const {c : A → R} (h : Computable fun a => algebraMap R AlgNumbers (c a)) :
    IsUniformlyComputable2 e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => ExplicitRepresentation.algebraMap_const h

theorem IsUniformlyComputable2.exists_aux_bound_of_ack_estimates {n : A → ℕ} (h : Computable n) : IsUniformlyComputable2 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => ExplicitRepresentation.exists_aux_bound_of_ack_estimates h

theorem IsUniformlyComputable2.int {n : A → ℤ} (h : Computable n) : IsUniformlyComputable2 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => ExplicitRepresentation.int h

theorem IsUniformlyComputable2.zero28 : IsUniformlyComputable2 e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => ExplicitRepresentation.zero28

theorem IsUniformlyComputable2.one2 : IsUniformlyComputable2 e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => ExplicitRepresentation.one2

theorem IsUniformlyComputable2.ofNat3 (n : ℕ) [n.AtLeastTwo] :
    IsUniformlyComputable2 e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => ExplicitRepresentation.ofNat3 _

theorem IsUniformlyComputable2.add (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) : IsUniformlyComputable2 e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem IsUniformlyComputable2.mul (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) : IsUniformlyComputable2 e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem IsUniformlyComputable2.sub2 (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) : IsUniformlyComputable2 e fun a i v => F a i v - G a i v :=
  fun n => (h n).sub2 (k n)

theorem IsUniformlyComputable2.isBetweenAt_of_affine (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) : IsUniformlyComputable2 e fun a i v => F a i v / G a i v :=
  fun n => (h n).isBetweenAt_of_affine (k n)

theorem IsUniformlyComputable2.neg2 (h : IsUniformlyComputable2 e F) : IsUniformlyComputable2 e fun a i v => -F a i v :=
  fun n => (h n).neg2

theorem IsUniformlyComputable2.inv2 (h : IsUniformlyComputable2 e F) : IsUniformlyComputable2 e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).inv2

theorem IsUniformlyComputable2.pow (h : IsUniformlyComputable2 e F) {n : A → ℕ} (hn : Computable n) : IsUniformlyComputable2 e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem IsUniformlyComputable2.ite_guard {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) :
    IsUniformlyComputable2 e fun a i v => if q a then F a i v else G a i v :=
  fun n => ExplicitRepresentation.ite_guard hq (h n) (k n)

theorem IsUniformlyComputable2.list_sum {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : IsUniformlyComputable2 e F) {l : A → List B}
    (hl : Computable l) : IsUniformlyComputable2 e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).list_sum hl

theorem IsUniformlyComputable2.list_prod2 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : IsUniformlyComputable2 e F) {l : A → List B}
    (hl : Computable l) : IsUniformlyComputable2 e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).list_prod2 hl

theorem IsUniformlyComputable2.range_sum {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : IsUniformlyComputable2 e F) {n : A → ℕ}
    (hn : Computable n) : IsUniformlyComputable2 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).range_sum hn

theorem IsUniformlyComputable2.range_prod {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : IsUniformlyComputable2 e F) {n : A → ℕ}
    (hn : Computable n) : IsUniformlyComputable2 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).range_prod hn

theorem IsUniformlyComputable2.fintype_sum [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, IsUniformlyComputable2 e (F k)) :
    IsUniformlyComputable2 e fun a i v => ∑ k, F k a i v :=
  fun n => ExplicitRepresentation.fintype_sum fun k => h k n

theorem IsUniformlyComputable2.fintype_prod2 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, IsUniformlyComputable2 e (F k)) :
    IsUniformlyComputable2 e fun a i v => ∏ k, F k a i v :=
  fun n => ExplicitRepresentation.fintype_prod2 fun k => h k n

theorem IsUniformlyComputable2.eq (h : IsUniformlyComputable2 e F) (k : IsUniformlyComputable2 e G) : IsUniformlyDefinable e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem IsUniformlyDefinable.congr (h : IsUniformlyDefinable e P) (k : ∀ a i v, P a i v ↔ Q a i v) : IsUniformlyDefinable e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem IsUniformlyDefinable.comp (h : IsUniformlyDefinable e P) {g : B → A} (hg : Computable g) : IsUniformlyDefinable e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem IsUniformlyDefinable.of_computablePred {q : A → Prop} (hq : ComputablePred q) : IsUniformlyDefinable e fun a i (_ : ι → Ω i) => q a :=
  fun _ => IsFormulaDefinable.of_computablePred hq

theorem IsUniformlyDefinable.const5 (q : Prop) [Decidable q] : IsUniformlyDefinable e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => IsFormulaDefinable.const5 q

theorem IsUniformlyDefinable.negation (h : IsUniformlyDefinable e P) : IsUniformlyDefinable e fun a i v => ¬ P a i v :=
  fun n => (h n).negation

theorem IsUniformlyDefinable.conj2 (h : IsUniformlyDefinable e P) (k : IsUniformlyDefinable e Q) : IsUniformlyDefinable e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).conj2 (k n)

theorem IsUniformlyDefinable.disjunction (h : IsUniformlyDefinable e P) (k : IsUniformlyDefinable e Q) : IsUniformlyDefinable e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).disjunction (k n)

theorem IsUniformlyDefinable.imp_of_const (h : IsUniformlyDefinable e P) (k : IsUniformlyDefinable e Q) : IsUniformlyDefinable e fun a i v => P a i v → Q a i v :=
  fun n => (h n).imp_of_const (k n)

theorem IsUniformlyDefinable.iff (h : IsUniformlyDefinable e P) (k : IsUniformlyDefinable e Q) : IsUniformlyDefinable e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem IsUniformlyDefinable.forall_mem_list2 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : IsUniformlyDefinable e P) {l : A → List B}
    (hl : Computable l) : IsUniformlyDefinable e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).forall_mem_list2 hl

theorem IsUniformlyDefinable.exists_mem_list2 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : IsUniformlyDefinable e P) {l : A → List B}
    (hl : Computable l) : IsUniformlyDefinable e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).exists_mem_list2 hl

theorem IsUniformlyDefinable.forall_lt2 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : IsUniformlyDefinable e P) {n : A → ℕ}
    (hn : Computable n) : IsUniformlyDefinable e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).forall_lt2 hn

theorem IsUniformlyDefinable.exists_lt2 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : IsUniformlyDefinable e P) {n : A → ℕ}
    (hn : Computable n) : IsUniformlyDefinable e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).exists_lt2 hn

theorem IsUniformlyDefinable.forall_finite [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, IsUniformlyDefinable e (P k)) :
    IsUniformlyDefinable e fun a i v => ∀ k, P k a i v :=
  fun n => IsFormulaDefinable.forall_finite fun k => h k n

theorem IsUniformlyDefinable.exists_finite [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, IsUniformlyDefinable e (P k)) :
    IsUniformlyDefinable e fun a i v => ∃ k, P k a i v :=
  fun n => IsFormulaDefinable.exists_finite fun k => h k n

theorem IsUniformlyDefinable.base_proof {e : ∀ i, AlgNumbers →+* Ω i} (h : IsUniformlyDefinable (fun i => (e i).comp (algebraMap R AlgNumbers)) P) : IsUniformlyDefinable e P :=
  fun n => (h n).base_proof

theorem IsUniformlyDefinable.pull {J : Type 1} (h : IsUniformlyDefinable e P) (s : J → I) :
    IsUniformlyDefinable (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem IsUniformlyComputable2.comp_reindex3 (h : IsUniformlyComputable2 e F) (s : ι → κ) : IsUniformlyComputable2 e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem IsUniformlyDefinable.comp_reindex3 (h : IsUniformlyDefinable e P) (s : ι → κ) : IsUniformlyDefinable e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem IsUniformlyDefinable.reindex_nat [Finite ι] (h : IsUniformlyDefinable e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    IsFormulaDefinable e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).reindex2 (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (tailComplementSum.list_get_default (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem exists_fin_block {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : IsFormulaDefinable e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    IsFormulaDefinable e fun a i v => ∃ y, Q a i v y := by
  refine (h.exists_list (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [prepend_length_add hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [prepend_length_add hw]
    convert q using 2 with k
    rw [prepend_lt_length _ (hw.symm ▸ (ε k).2)]
    simp

theorem IsUniformlyDefinable.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsUniformlyDefinable e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    IsUniformlyDefinable e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => exists_fin_block ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem IsUniformlyDefinable.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsUniformlyDefinable e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    IsUniformlyDefinable e fun a i x => ∀ y, P a i x y :=
  (IsUniformlyDefinable.ex (P := fun a i x y => ¬ P a i x y) h.negation).negation.congr fun _ _ _ => by simp

theorem IsUniformlyDefinable.exists_option {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : IsUniformlyDefinable e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    IsUniformlyDefinable e fun a i x => ∃ y, P a i x y :=
  (IsUniformlyDefinable.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.comp_reindex3 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem IsUniformlyDefinable.forall_scalar {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : IsUniformlyDefinable e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    IsUniformlyDefinable e fun a i x => ∀ y, P a i x y :=
  (IsUniformlyDefinable.exists_option (P := fun a i x y => ¬ P a i x y) h.negation).negation.congr fun _ _ _ => by simp

theorem IsUniformlyDefinable.exists_prod {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : IsUniformlyDefinable e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    IsUniformlyDefinable e fun a i x => ∃ y, P a i x y :=
  (IsUniformlyDefinable.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem IsUniformlyDefinable.forall_matrix {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : IsUniformlyDefinable e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    IsUniformlyDefinable e fun a i x => ∀ y, P a i x y :=
  (IsUniformlyDefinable.exists_prod (P := fun a i x y => ¬ P a i x y) h.negation).negation.congr fun _ _ _ => by simp

theorem IsUniformlyDefinable.subst [Finite ι] (h : IsUniformlyDefinable e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyDefinable e fun a i x => P a i fun k => t k a i x :=
  (IsUniformlyDefinable.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((IsUniformlyDefinable.forall_finite fun k => (IsUniformlyComputable2.coord3 (Sum.inr k : κ ⊕ ι)).eq ((ht k).comp_reindex3 Sum.inl)).conj2
      (h.comp_reindex3 Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem IsUniformlyDefinable.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, IsUniformlyComputable2 e fun a i x => s a i x k)
    (ht : ∀ k, IsUniformlyComputable2 e fun a i x => t a i x k) : IsUniformlyDefinable e fun a i x => s a i x = t a i x :=
  (IsUniformlyDefinable.forall_finite fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem IsUniformlyDefinable.mul_vec_eq_of_cm_fixed_torsion [Finite κ] (s t : κ → ι) :
    IsUniformlyDefinable e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  IsUniformlyDefinable.fun (fun k => IsUniformlyComputable2.coord3 (s k)) fun k => IsUniformlyComputable2.coord3 (t k)

theorem IsUniformlyDefinable.eq_zero4 [Finite κ] (s : κ → ι) : IsUniformlyDefinable e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  IsUniformlyDefinable.fun (t := fun _ _ _ => 0) (fun k => IsUniformlyComputable2.coord3 (s k)) fun _ => IsUniformlyComputable2.zero28

theorem IsUniformlyDefinable.exists_smul_eq3 [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, IsUniformlyComputable2 e fun a i x => s a i x k) (ht : ∀ k, IsUniformlyComputable2 e fun a i x => t a i x k) :
    IsUniformlyDefinable e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  IsUniformlyDefinable.exists_option (P := fun a i x c => s a i x = c • t a i x)
    (IsUniformlyDefinable.fun (fun k => (hs k).comp_reindex3 some) fun k => (IsUniformlyComputable2.coord3 none).mul ((ht k).comp_reindex3 some))

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem encard_le_iff_enum {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem IsUniformlyDefinable.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsUniformlyDefinable e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : IsUniformlyDefinable e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : IsFormulaDefinable e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.reindex_nat (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact tailComplementSum.add (Computable.const _) (tailComplementSum.add (tailComplementSum.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : IsFormulaDefinable e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    IsFormulaDefinable.exists_lt2 (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (IsFormulaDefinable.forall_finite fun k => (ExplicitRepresentation.coord3 (Computable.const _)).eq (ExplicitRepresentation.coord3 (tailComplementSum.add (Computable.const _)
        (tailComplementSum.add (tailComplementSum.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (exists_fin_block ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.imp_of_const h2).negation).negation
  refine (h3.exists_list (tailComplementSum.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (encard_le_iff_enum 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [prepend_length_add hw] at q
    exact ⟨fun j k => extendSeqByList w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [prepend_length_add hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have hDivEq : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, prepend_lt_length _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, hDivEq]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact IsUniformlyComputable2.coord3 _ | exact IsUniformlyComputable2.zero28 | exact IsUniformlyComputable2.one2 | exact IsUniformlyComputable2.ofNat3 _
  | refine IsUniformlyComputable2.add ?_ ?_ | refine IsUniformlyComputable2.sub2 ?_ ?_ | refine IsUniformlyComputable2.mul ?_ ?_ | refine IsUniformlyComputable2.isBetweenAt_of_affine ?_ ?_
  | refine IsUniformlyComputable2.neg2 ?_ | refine IsUniformlyComputable2.inv2 ?_ | refine IsUniformlyComputable2.pow ?_ (Computable.const _)
  | refine IsUniformlyComputable2.fintype_sum fun _ => ?_ | refine IsUniformlyComputable2.fintype_prod2 fun _ => ?_)

macro "discharge_recursive_bounds" : tactic => `(tactic| repeat' first
  | assumption | exact IsUniformlyDefinable.mul_vec_eq_of_cm_fixed_torsion _ _ | exact IsUniformlyDefinable.eq_zero4 _
  | refine IsUniformlyDefinable.negation ?_ | refine IsUniformlyDefinable.conj2 ?_ ?_ | refine IsUniformlyDefinable.disjunction ?_ ?_ | refine IsUniformlyDefinable.iff ?_ ?_
  | refine IsUniformlyDefinable.imp_of_const ?_ ?_ | refine IsUniformlyDefinable.forall_scalar ?_ | refine IsUniformlyDefinable.exists_option ?_ | refine IsUniformlyDefinable.forall_matrix ?_
  | refine IsUniformlyDefinable.exists_prod ?_ | refine IsUniformlyDefinable.all ?_ | refine IsUniformlyDefinable.ex ?_
  | refine IsUniformlyDefinable.forall_finite fun _ => ?_ | refine IsUniformlyDefinable.exists_finite fun _ => ?_ | exact IsUniformlyDefinable.const5 _)

example : IsUniformlyDefinable e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  discharge_recursive_bounds

end Computable2
