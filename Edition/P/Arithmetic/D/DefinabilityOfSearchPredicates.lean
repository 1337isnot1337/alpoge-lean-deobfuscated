/- Reading edition
Establishes closure of definability under pointwise equivalence and primitive recursive
reindexing, then applies the assumed closure properties to predicates involving search
procedures.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateDefinabilityStep

open V.SchemeSetting2

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem definable_congr {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) (e : ∀ a x, R a x ↔ S a x) :
    IsDiophantineRel S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem definable_pred_congr {R S : α → (ℕ → ℂ) → Prop} (h : IsDecidableDiophantine R) (e : ∀ a x, R a x ↔ S a x) :
    IsDecidableDiophantine S :=
  ⟨definable_congr h.1 e, definable_congr h.2 fun a x => not_congr (e a x)⟩

theorem interp_congr {φ ψ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) (e : ∀ a x, φ a x = ψ a x) : HasDefinableGraph ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computable_pred_of_primrec_pred {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem definable_pred_of_primrec_pred (dl : DiophantineRelationClosure) {P : α → Prop} (h : PrimrecPred P) :
    IsDecidableDiophantine fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (computable_pred_of_primrec_pred h), dl.pure (computable_pred_of_primrec_pred h.not)⟩

theorem definable_fun_comp_primrec (hDefClosure : DefinableFunctionClosure) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : HasDefinableGraph φ) (hf : Primrec f) :
    HasDefinableGraph fun a x => φ (f a) x :=
  hDefClosure.comp h hf.to_comp Computable.snd

theorem interp_natCast (hDefClosure : DefinableFunctionClosure) {n : α → ℕ} (hn : Primrec n) : HasDefinableGraph fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := hDefClosure.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (hDefClosure.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact interp_congr this fun a x => by simp

theorem interp_representativeOrZero (hDefClosure : DefinableFunctionClosure) {T : α → List ℕ} (hT : Primrec T) :
    HasDefinableGraph fun (p : α × ℕ) x => selectCoordinates (T p.1) x p.2 :=
  hDefClosure.pick hT.to_comp (hDefClosure.var Computable.snd)

theorem definable_search_relation (cl : PolyFamilyClosure) (hDefClosure : DefinableFunctionClosure) {Q : α → SignedPolynomialCode} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    IsDecidableDiophantine fun a x => IsSimpleRootRelation (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := hDefClosure.cons hφ hψ
  have h1 := hDefClosure.eq (hDefClosure.val hQ.to_comp hc) (hDefClosure.int (Computable.const 0))
  have h2 := hDefClosure.not (hDefClosure.eq (hDefClosure.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (hDefClosure.int (Computable.const 0)))
  exact definable_pred_congr (hDefClosure.and h1 h2) fun a x => by simp [IsSimpleRootRelation]

end ArithmeticCore.SearchHeights2.CertificateDefinabilityStep
