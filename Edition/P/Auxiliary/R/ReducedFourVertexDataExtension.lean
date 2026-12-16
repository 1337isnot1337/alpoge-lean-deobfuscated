/- Reading edition
Defines the hat polynomial and the structure of reduced four-vertex data, proves that sums
over embedded coordinates equal sums over zero-extended functions, and derives reduced
data from any four-vertex representation.
-/

module
public import P.Auxiliary.A.AdmissibleParameterExistence
public import P.Auxiliary.B.BoundedRepresentationClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : GadgetParams}

abbrev SplitVertexFamily (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (BlockCoordinate x w → F) → (BlockCoordinate c w → F) →
  (BlockCoordinate (x + 1 - c) w → F) → LaurentPoly

def hat (P : SplitVertexFamily x w) (c : Fin (x + 1)) (X : Fin 4 → BlockCoordinate x w → F) : LaurentPoly :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure ReducedFourVertexData (D i : ℕ) (p : GadgetParams) (x w s : ℕ) where
  P : SplitVertexFamily x w
  G : Bool → (Fin 4 → BlockCoordinate x w → F) → LaurentPoly
  composeStep : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → BlockCoordinate x w → F}
    {f : (ι → F) → BlockCoordinate c w → F} {t : (ι → F) → BlockCoordinate (x + 1 - c) w → F},
    (∀ k, DependsOnOneCoord (θ · k)) → (∀ k, DependsOnOneCoord (X · k)) → (∀ k, DependsOnOneCoord (f · k)) → (∀ k, DependsOnOneCoord (t · k)) →
    BoundedRepresentation D i s fun z => P c v (θ z) (X z) (f z) (t z)
  measurable2 : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → BlockCoordinate x w → F}, (∀ v k, DependsOnOneCoord (X · v k)) → hasSizeBound s fun z => G b (X z)
  normBound6 : ∀ b X, norm2 D (G b X) ≤ 2 ^ (2 * s)
  degree_blockSum_ge : ∀ X, IsSplitGadget D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma ReducedFourVertexData.aux_branch_bounded (S : ReducedFourVertexData D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → BlockCoordinate x w → F}
    (h : ∀ v k, DependsOnOneCoord (X · v k)) : BoundedRepresentation D i s fun z => S.G b (X z) :=
  ⟨S.measurable2 b h, fun z => ⟨(S.degree_blockSum_ge (X z)).varsInRange (some b), S.normBound6 b (X z)⟩⟩

lemma sum_eq_sum_extend_zero {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → LaurentPoly)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_indicator_support_eq_extend]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [bool_indicator_of_true (h y hy), one_mul]

lemma sum_four_eq_sum_extend_zero {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → LaurentPoly) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (sum_eq_sum_extend_zero e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (sum_eq_sum_extend_zero e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (sum_eq_sum_extend_zero e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_eq_sum_extend_zero e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma sum_fin_four_eq_iterated_sum {α : Type} [Fintype α] (H : α → α → α → α → LaurentPoly) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : BlockCoordinate c w ↪ BlockCoordinate (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def hi2 (c : Fin (x + 1)) : BlockCoordinate (x + 1 - c) w ↪ BlockCoordinate (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma mem_range_lo_of_lt {c : Fin (x + 1)} {q : BlockCoordinate (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma mem_range_hi_of_not_lt {c : Fin (x + 1)} {q : BlockCoordinate (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, hi2 c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma dependsOnOneCoord_extend {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, DependsOnOneCoord (f · k)) (b) :
    DependsOnOneCoord fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.DependsOnOneCoord.dite2 (fun _ => hf _) fun _ => Comp.DependsOnOneCoord.const 0

theorem reduced_data_of_four_vertex_rep (h : HasFourVertexRepresentation D i p x w s) : Nonempty (ReducedFourVertexData D i p x w s) := by
  obtain ⟨A, G, hA, hG, hAuxA, hAuxG, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (hi2 c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    composeStep := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => BoundedRepresentation.comp ⟨hA c v, hAuxA c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact dependsOnOneCoord_extend (lo c) hf j
      · exact dependsOnOneCoord_extend (hi2 c) ht j
    measurable2 := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    normBound6 := fun b X => hAuxG b _
    degree_blockSum_ge := fun X => ?_ }⟩
  refine (congrArg₂ (IsSplitGadget D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (BlockCoordinate (x + 1) w → F) → (BlockCoordinate (x + 1) w → F) → (BlockCoordinate (x + 1) w → F) → (BlockCoordinate (x + 1) w → F) → LaurentPoly :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, hi2 c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : BlockCoordinate (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (mem_range_lo_of_lt hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : BlockCoordinate (x + 1) w, (¬ ∃ r, hi2 c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (mem_range_hi_of_not_lt hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((sum_four_eq_sum_extend_zero (lo c) (hi2 c) H hs).symm.trans (sum_fin_four_eq_iterated_sum H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
