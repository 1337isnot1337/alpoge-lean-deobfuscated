/- Reading edition
Proves complexity bounds showing definable relations are closed under constants, negation,
finite conjunction, polynomial zero sets, existential projection and reindexing, with
explicit encoding growth functions.
-/

import P.Vojta.C.ComputableDiophantineClosureProof
noncomputable section
namespace ArithmeticCore.Vojta
namespace DefinabilityClosureProof
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable

theorem IsBoundedDiophantine.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (hb : b ≤ b') : IsBoundedDiophantine b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def BoundsListEncoding (labelCost : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ labelCost b

theorem constant_relation_bound (V : Type) (p : Prop) :
    IsBoundedDiophantine (encode ([[(false, [])]] : List SignedPolynomialCode)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [SignedPolynomialCode.val] at this

theorem negation_bound {N : List SignedPolynomialCode → List SignedPolynomialCode} (hN : ∀ E x, ¬HasAuxiliarySolution E x ↔ HasAuxiliarySolution (N E) x) {negBound : ℕ → ℕ}
    (hEncodeN : ∀ a b, encode a ≤ b → encode (N a) ≤ negBound b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : IsBoundedDiophantine b R) : IsBoundedDiophantine (negBound b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, hEncodeN E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem forall_bound {A : List (List SignedPolynomialCode) → List SignedPolynomialCode} (hA : ∀ L x, solvesAllBlocks L x ↔ HasAuxiliarySolution (A L) x) {LinearGroup : ℕ → ℕ}
    (hEncodeA : ∀ a b, encode a ≤ b → encode (A a) ≤ LinearGroup b) {labelCost : ℕ → ℕ} (hCost3 : BoundsListEncoding labelCost)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (hIndexJ : Nat.card J ≤ b) (h : ∀ j, IsBoundedDiophantine b (R j)) :
    IsBoundedDiophantine (LinearGroup (labelCost b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', hEncodeA L _ (hCost3 _ L b (by simpa [hL] using hIndexJ) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (HasAuxiliarySolution (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, getD_ofFn _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold solvesAllBlocks
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem zero_set_bound (T : AuxiliaryInputs) {labelCost : ℕ → ℕ} (hCost3 : BoundsListEncoding labelCost) {Z : SignedPolynomialCode → List SignedPolynomialCode}
    (hDataZ : ∀ c x, aeval x (SignedPolynomialCode.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ HasAuxiliarySolution (Z c) x) {sizeBound17 : ℕ → ℕ}
    (hEncodeZ : ∀ a b, encode a ≤ b → encode (Z a) ≤ sizeBound17 b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : polynomialSize3 p ≤ b) : IsBoundedDiophantine (sizeBound17 (labelCost (b + (labelCost (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have hCoeffSumLe : coeffNorm12 p ≤ b := by unfold polynomialSize3 at hp; unfold coeffNorm12; omega
  have hDegLe : p.totalDegree ≤ b := by unfold polynomialSize3 at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, hCodeSpec⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, hEncodeZ r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (vars_card_le_coeffAbsSum_mul_degree p).trans (Nat.mul_le_mul hCoeffSumLe hDegLe)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans hDegLe
    have hLenLe : r.length ≤ b := by
      rw [hlen]
      have := coeff_norm_rename_le6 φ p
      rw [← hf] at this
      exact this.trans hCoeffSumLe
    refine hCost3 _ r _ (by omega) fun m hm => ?_
    have hd := hCodeSpec m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have hIMemVars : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at hIMemVars
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p hIMemVars)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := hCost3 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := encode_pair_le m.1 m.2
    have h4 := encode_bool_le_one m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (labelCost (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← hDataZ r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (SignedPolynomialCode.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem encode_pair_bound {labelCost : ℕ → ℕ} (hCost3 : BoundsListEncoding labelCost) (E : List SignedPolynomialCode) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : ProjectionCode) ≤ (b + labelCost ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := hCost3 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => encode_option_le q b (ht q hq)
  exact (encode_pair_le E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem exists_bound6 (S : CodeSizeBounds) {U : ProjectionCode → List SignedPolynomialCode} (hU : ∀ a x, HasWitnessExtension a x ↔ HasAuxiliarySolution (U a) x) {costBound2 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ costBound2 b) {labelCost : ℕ → ℕ} (hCost3 : BoundsListEncoding labelCost)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : IsBoundedDiophantine b R) :
    IsBoundedDiophantine (costBound2 ((b + labelCost ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have exists_quadratic_killing_bound : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have hVKf : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (encode_pair_bound hCost3 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (exists_quadratic_killing_bound i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, slotValue s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, getD_ofFn _ _ hi]
      unfold slotValue
      rw [hsi]
      rcases hvi2 : v i with _ | a' | w
      · simp [sf, hvi2]
      · simp [sf, v', hvi2]
      · simp only [sf, hvi2, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← hvi2]
        exact hza i w hvi2
    rw [← hU]
    unfold HasWitnessExtension
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (satisfaction_iff_of_eq_below_encode S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := hVKf i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (satisfaction_iff_of_eq_below_encode S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem reindex_bound (S : CodeSizeBounds) {U : ProjectionCode → List SignedPolynomialCode} (hU : ∀ a x, HasWitnessExtension a x ↔ HasAuxiliarySolution (U a) x) {costBound2 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ costBound2 b) {labelCost : ℕ → ℕ} (hCost3 : BoundsListEncoding labelCost)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : IsBoundedDiophantine b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List SignedPolynomialCode, encode E ≤ costBound2 ((b + labelCost ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ HasAuxiliarySolution E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (encode_pair_bound hCost3 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, slotValue s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold slotValue
      rw [hs, getD_ofFn _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold HasWitnessExtension
    exact ⟨fun h => ⟨fun _ => 0, (satisfaction_iff_of_eq_below_encode S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (satisfaction_iff_of_eq_below_encode S (pt z)).1 hz⟩

end DefinabilityClosureProof
end ArithmeticCore.Vojta
