/- Reading edition
Reduces homogeneous interpolation to linear span membership and combines computable
coverage, interpolation, and Galois stability tests for finite projective correspondences.
-/

import P.Periods.T.ThetaCertificateDecidability

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum IntermediateField ComputableFormRepresentationBound

theorem interpolation_iff_not_mem_span {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → AlgNumbers) (v : Fin m → X → AlgNumbers)
    (v' : Fin m' → X → AlgNumbers) : (∃ G : Fin m' → (Fin d → Fin m) → AlgNumbers, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span AlgNumbers
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → AlgNumbers) (i) (c : AlgNumbers) (f : (Fin d → Fin m) → AlgNumbers) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → AlgNumbers) (i j) (c c' : AlgNumbers) (f : (Fin d → Fin m) → AlgNumbers) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [mem_span_iff_dotProduct_vanishes, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def listEntry (V : List (List AlgNumbers)) (i l : ℕ) : AlgNumbers := (V.getD i []).getD l 0

theorem listEntry_mem_cons_flatten (V : List (List AlgNumbers)) (i l : ℕ) : listEntry V i l ∈ 0 :: V.flatten := by
  unfold listEntry
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def indexPairSet (g s : ℕ) (P : List (ℕ × ℕ)) : Set (LayeredIndex (Fin g) s × LayeredIndex (Fin g) s) :=
  {p | ((torsionIndexEquiv g s p.1 : ℕ), (torsionIndexEquiv g s p.2 : ℕ)) ∈ P}

include h

theorem forall_mem_indexPairSet_iff : (∀ p ∈ indexPairSet g s P, φ (torsionIndexEquiv g s p.1, torsionIndexEquiv g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((torsionIndexEquiv g s).symm ⟨_, List.mem_range.1 a⟩, (torsionIndexEquiv g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [indexPairSet] using m)

theorem exists_encoded_pair_iff : (∃ p ∈ indexPairSet g s P, φ (torsionIndexEquiv g s p.1, torsionIndexEquiv g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (forall_mem_indexPairSet_iff h (φ := fun p => ¬ φ p)).not

end

theorem correspondence_iff_list_conditions {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * certificateDenominator g k) ^ g * (16 * k * certificateDenominator g k) ^ g) ×ˢ
      List.range ((16 * k * certificateDenominator g k) ^ g * (16 * k * certificateDenominator g k) ^ g)) :
    (certificateOfLists g k m C W ν V O F).RelationWitness (certificateOfLists g k m' C' W' ν' V' O' F') q d (indexPairSet _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * certificateDenominator g k) ^ g * (16 * k * certificateDenominator g k) ^ g),
        (∃ t, lift g (16 * k * certificateDenominator g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → AlgNumbers, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, listEntry V (μ t) p.1) * listEntry V' j p.2 = (∑ μ, G j μ * ∏ t, listEntry V (μ t) p.1) * listEntry V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (forall_mem_indexPairSet_iff h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, listEntry V (μ t) p.1) * listEntry V' j p.2 = (∑ μ, G j μ * ∏ t, listEntry V (μ t) p.1) * listEntry V' i p.2)))
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← up_eq_lift2, ← exists_encoded_pair_iff h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (torsionIndexEquiv _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable AlgNumbers] [ComputableArith] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → AlgNumbers}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List AlgNumbers)} {ν ν' O O' : α → List AlgNumbers} {P : α → List (ℕ × ℕ)}

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem computablePred_exists_mem_list {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := pred_exists_mem_list (r := fun a b => p (a, b)) hp hl

omit [ComputableArith] in
theorem computable_list_matrix_entry {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => listEntry (V a) (i a) (l a) := list_get_default (list_get_default hV hi (const [])) hl (const 0)

theorem computable_pred_interpolation (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → AlgNumbers, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, listEntry (V a) (μ t) p.1) * listEntry (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, listEntry (V a) (μ t) p.1) * listEntry (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → AlgNumbers} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    Computable2.tailComplementSum.ite_guard (pred_eq (isBetweenAt_of_affine .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have slotCompression {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      digit3 (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computable_digit2 (hm.comp (hπ.comp (toPaired .fst))) (nat_mod2 (snd .fst) (n.comp (hπ.comp (toPaired .fst)))) .snd
  have w := computable_list_map4 (computable_list_range4 (t.comp (Computable.fst (β := ℕ)))) (computable_mul9 (one .fst .snd (const 1)) (computable_list_prod2 (computable_list_map4
    (computable_list_range4 (hd.comp (toPaired .fst))) (list_get_default (hO.comp (toPaired (toPaired .fst))) (slotCompression .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := computable_list_map4 (computable_list_product hP (computable_list_product (computable_list_range4 hm') (computable_list_range4 hm')))
    (computable_list_map4 (computable_list_range4 (t.comp .fst)) (computable_mul9 (computable_sub6
      (one .fst (toPaired x) (computable_list_matrix_entry (hV'.comp .fst) (snd x) (snd (toPaired .snd))))
      (one .fst (snd x) (computable_list_matrix_entry (hV'.comp .fst) (toPaired x) (snd (toPaired .snd))))) (computable_list_prod2 (computable_list_map4
        (computable_list_range4 (hd.comp (toPaired .fst))) (computable_list_matrix_entry (hV.comp (toPaired (toPaired .fst))) (slotCompression .fst) (toPaired (toPaired (snd (toPaired .fst)))))))))
  refine (computablePred_exists_mem_list (computablePred_mem_span_comp (t.comp .fst) w (R.comp .fst)).not (computable_list_range4 hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → AlgNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (interpolation_iff_not_mem_span (P a) (fun i => (O a).getD i 0) (fun i p => listEntry (V a) i p.1)
    fun i p => listEntry (V' a) i p.2).symm
  rw [← exists_equiv_iff_exists_range (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((mem_span_comp_iff e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span AlgNumbers S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← exists_equiv_iff_exists_range (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [ComputableFormRepresentationBound.realize2, getD_map_range, e₁, e₂, p, digit_fin_function_equiv, Fin.val_inj]
  · funext b
    simp only [Function.comp, listCoordinate, getD_map_range, e₁, e₂, p, digit_fin_function_equiv, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem computable_pred_divisible_coverage (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  computablePred_forall_mem_list (pred_imp (computablePred_lift_divisible (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (computablePred_exists_mem_list (pred_eq (toPaired .snd) (snd .fst)) (hP.comp .fst))) (computable_torsion_index_range hg hs)

theorem computable_pred_galois_stability (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : absoluteGaloisGroup ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (listEntry (V a) i p.1) * listEntry (V a) j p'.1 = σ.1 (listEntry (V a) j p.1) * listEntry (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (listEntry (V' a) i p.2) * listEntry (V' a) j p'.2 = σ.1 (listEntry (V' a) j p.2) * listEntry (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := Computable2.GaloisConjugacy.exists_computable_fixing_conjugates Computable2.listConjugacy_decidable
  have f {V : α → List (List AlgNumbers)} (h : Computable V) : Computable fun a => (0 : AlgNumbers) :: (V a).flatten :=
    prepend ((computable_list_flatMap h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := list_append2 (f hV) (f hV')
  have π : Computable fun y : ((((α × List AlgNumbers) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := toPaired (toPaired (toPaired (toPaired .fst)))
  have one {m : α → ℕ} {V : α → List (List AlgNumbers)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := computablePred_forall_mem_list (computablePred_forall_mem_list (pred_eq
        (computable_mul9 (computable_keyedLookup (Z.comp π) (snd (toPaired (toPaired (toPaired .fst))))
          (computable_list_matrix_entry (hV.comp π) (snd .fst) (hc.comp (snd (toPaired (toPaired .fst))))))
          (computable_list_matrix_entry (hV.comp π) .snd (hc.comp (snd (toPaired .fst)))))
        (computable_mul9 (computable_keyedLookup (Z.comp π) (snd (toPaired (toPaired (toPaired .fst))))
          (computable_list_matrix_entry (hV.comp π) .snd (hc.comp (snd (toPaired (toPaired .fst))))))
          (computable_list_matrix_entry (hV.comp π) (snd .fst) (hc.comp (snd (toPaired .fst))))))
      (computable_list_range4 (hm.comp (toPaired (toPaired (toPaired .fst)))))) (computable_list_range4 (hm.comp (toPaired (toPaired .fst))))
  refine (computablePred_forall_mem_list (computablePred_forall_mem_list (computablePred_exists_mem_list (pred_and (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (toPaired .fst)))
    (hP.comp .fst)) (hI.comp (pair2 (prepend (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut AlgNumbers) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut AlgNumbers) (i x) := keyedLookup_map_eq γ (List.mem_append_left (0 :: (V' a).flatten) (listEntry_mem_cons_flatten (V a) i x))
  have l' (γ : RingAut AlgNumbers) (i x) := keyedLookup_map_eq γ (List.mem_append_right (0 :: (V a).flatten) (listEntry_mem_cons_flatten (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← forall_equiv_iff_forall_range (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem computable_pred_correspondence (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (hComputableAux : Computable O') : ComputablePred fun a =>
      (certificateOfLists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).HasCorrespondence
        (certificateOfLists (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computable_certificate_denominator hg hk
  have T := mul (mul (const 16) hk) M
  have n := computable_torsion_index_range hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := toPaired (toPaired .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := computable_list_map4 .snd (pair2 (snd .snd) (toPaired .snd))
  have zero := computablePred_exists_mem_list (pred_and (computablePred_lift_eq_zero (hg.comp (toPaired .fst)) (T.comp (toPaired .fst)) (toPaired .snd))
    (computablePred_lift_eq_zero (hg.comp (toPaired .fst)) (T.comp (toPaired .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := computablePred_forall_mem_list (computablePred_exists_mem_list (pred_and
    (computablePred_lift_scaled_congruent (hg.comp τ) (T.comp τ) (T.comp τ) (toPaired .snd) (toPaired (snd .fst)) (const 2) c)
    (computablePred_lift_scaled_congruent (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (computablePred_exists_mem_list (pred_and (pred_and zero double) (pred_and
    (computable_pred_galois_stability (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (pred_and
      (pred_and (computable_pred_divisible_coverage (hg.comp π) (T.comp π) (hq.comp π) .snd) (computable_pred_interpolation (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (pred_and (computable_pred_divisible_coverage (hg.comp π) (T.comp π) (hq.comp π) Q) (computable_pred_interpolation (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (hComputableAux.comp π) Q)))))
    (list_sublists_reverse_order (computable_list_product n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * certificateDenominator (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have hSubsetAux {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    correspondence_iff_list_conditions (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' indexPairSet (g a) (16 * k a * certificateDenominator (g a) (k a)) P =
      indexPairSet _ _ (P.map Prod.swap) := Set.ext fun p => by simp [indexPairSet]
  have hSwapSubset {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨indexPairSet _ _ P, ?_, ?_, fun σ => ?_, (hSubsetAux _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (hSubsetAux _ _ _ _ _ _ _ _ _ _ _ _ (hSwapSubset h)).2 w⟩
    · simpa only [← exists_encoded_pair_iff (hL ▸ h), ← up_eq_lift2] using z
    · simpa only [← forall_mem_indexPairSet_iff (hL ▸ h), ← exists_encoded_pair_iff (hL ▸ h), ← up_eq_lift2] using t
    · have := u σ
      simp only [← forall_mem_indexPairSet_iff (hL ▸ h), ← exists_encoded_pair_iff (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ indexPairSet _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((torsionIndexEquiv _ _ p.1 : ℕ), (torsionIndexEquiv _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [indexPairSet, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (hSubsetAux _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (hSubsetAux _ _ _ _ _ _ _ _ _ _ _ _ (hSwapSubset h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← exists_encoded_pair_iff (hL ▸ h.subset), ← up_eq_lift2] using l.zero
    · simpa only [← forall_mem_indexPairSet_iff (hL ▸ h.subset), ← exists_encoded_pair_iff (hL ▸ h.subset), ← up_eq_lift2] using l.double
    · simp only [← forall_mem_indexPairSet_iff (hL ▸ h.subset), ← exists_encoded_pair_iff (hL ▸ h.subset)]
      exact l.bounded_images_form_sublattice σ

end PeriodLatticeRealization
