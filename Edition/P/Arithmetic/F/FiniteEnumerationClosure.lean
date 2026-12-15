/- Reading edition
Shows computable list enumerations of finite types are closed under ranges, products,
function spaces and composition by decomposing universal multisets over pairs and Fin
(m+1) functions.
-/

import P.Arithmetic.C.ComputableDefinabilityFramework

namespace ArithmeticCore.SearchHeights2

namespace EnumerationClosure

open Finset

variable {ι κ γ : Type}

theorem univ_prod_map_eq_bind [Fintype ι] [Fintype κ] (F : ι × κ → γ) :
    (univ : Finset (ι × κ)).val.map F = (univ : Finset ι).val.bind fun i =>
      (univ : Finset κ).val.map fun k => F (i, k) := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  change Multiset.map F ((univ : Finset ι).val.bind fun i => (univ : Finset κ).val.map (i, ·)) = _
  rw [Multiset.map_bind]
  simp only [Multiset.map_map]
  rfl

theorem univ_pi_succ_map_eq_bind [Fintype ι] (m : ℕ) (F : (Fin (m + 1) → ι) → γ) :
    (univ : Finset (Fin (m + 1) → ι)).val.map F = (univ : Finset ι).val.bind fun i =>
      (univ : Finset (Fin m → ι)).val.map fun g => F (Fin.cons i g) := by
  rw [← Multiset.map_univ_val_equiv (Fin.consEquiv fun _ : Fin (m + 1) => ι), Multiset.map_map]
  exact univ_prod_map_eq_bind (ι := ι) (κ := Fin m → ι) _

def cmFieldPropertiesProof {β : Type} (p : List β × ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]] (fun _ ws => p.1.flatMap fun b => ws.map (b :: ·)) p.2

theorem computable_listsOfLength2 {β : Type} [Primcodable β] : Computable (cmFieldPropertiesProof (β := β)) :=
  (Primrec.nat_rec (f := fun _ : List β => [[]])
    (g := fun l (p : ℕ × List (List β)) => l.flatMap fun b => p.2.map (b :: ·)) (Primrec.const _)
    (Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to_comp

theorem words_eq_univ_map_ofFn {β : Type} [Fintype ι] (e : ι → β) (L : List β)
    (hL : (L : Multiset β) = (univ : Finset ι).val.map e) (m : ℕ) :
    (cmFieldPropertiesProof (L, m) : Multiset (List β)) =
      (univ : Finset (Fin m → ι)).val.map fun f => List.ofFn fun i => e (f i) := by
  induction m with
  | zero => simp [cmFieldPropertiesProof, Finset.univ_unique]
  | succ m ih =>
    rw [univ_pi_succ_map_eq_bind]
    have : (cmFieldPropertiesProof (L, m + 1) : Multiset (List β)) =
        (L : Multiset β).bind fun b => (cmFieldPropertiesProof (L, m) : Multiset (List β)).map (b :: ·) := by
      simp only [Multiset.map_coe]
      rw [Multiset.coe_bind]
      rfl
    rw [this, ih, hL, Multiset.bind_map]
    simp only [Multiset.map_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem primrec_pairs_flatMap {β γ : Type} [Primcodable β] [Primcodable γ] :
    Primrec₂ fun (l : List β) (l' : List γ) => l.flatMap fun b => l'.map (Prod.mk b) :=
  (Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

end EnumerationClosure

open EnumerationClosure in
theorem enumeration_closure : EnumerationClosure where
  fin {α} _ {n} hn := ⟨fun a => List.range (n a), Primrec.list_range.to_comp.comp hn, fun a => by
    rw [Fin.univ_val_map]
    congr 1
    exact List.ext_getElem (by simp) (by simp)⟩
  prod {α β γ} _ _ _ {ι κ} _ _ {e e'} := by
    rintro ⟨l, hl, hle⟩ ⟨l', hl', hle'⟩
    refine ⟨fun a => (l a).flatMap fun b => (l' a).map (Prod.mk b),
      primrec_pairs_flatMap.to_comp.comp hl hl', fun a => ?_⟩
    rw [univ_prod_map_eq_bind, ← Multiset.coe_bind, hle, Multiset.bind_map]
    simp only [← Multiset.map_coe, hle', Multiset.map_map, Function.comp_def]
  pi {α β} _ _ {ι} _ {e n} hn := by
    rintro ⟨l, hl, hle⟩
    exact ⟨fun a => cmFieldPropertiesProof (l a, n a), computable_listsOfLength2.comp (hl.pair hn),
      fun a => words_eq_univ_map_ofFn (e a) (l a) (hle a) (n a)⟩
  comp {α β γ} _ _ _ {ι} _ {e f} := by
    rintro ⟨l, hl, hle⟩ hf
    exact ⟨fun c => l (f c), hl.comp hf, fun c => hle (f c)⟩

end ArithmeticCore.SearchHeights2
