/- Reading edition
Constructs quotient models of coded terms, represents terms and formulas by primitive
recursive computations with oracle access, and derives the computable bound principle.
-/

import P.AdditionalResults.M.ManySortedComputableBoundPrinciple
import P.AdditionalResults.P.PrimitiveRecursiveOracleCoding
set_option autoImplicit false

namespace EffectiveCompactness.OracleCoding
open Classical
noncomputable section
variable {σ : Type} {SubmoduleReindexing : σ → Type} [∀ s, Nonempty (SubmoduleReindexing s)]

def slice2 {s : σ} (a : SubmoduleReindexing s) : ∀ s, SubmoduleReindexing s := Function.update (fun _ => Classical.ofNonempty) s a
theorem slice_self {s : σ} (a : SubmoduleReindexing s) : slice2 a s = a := Function.update_self _ _ _
def hUS2 {s : σ} (F : (ℕ → ∀ s, SubmoduleReindexing s) → SubmoduleReindexing s) : depth4 (∀ s, SubmoduleReindexing s) := (fun w => slice2 (F w), fun _ _ => True)
omit [∀ s, Nonempty (SubmoduleReindexing s)] in
def relationSymbol {a b : σ} (r : SubmoduleReindexing a → SubmoduleReindexing b → Prop) : depth4 (∀ s, SubmoduleReindexing s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem val_function_symbol {D : ℕ → depth4 (∀ s, SubmoduleReindexing s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, SubmoduleReindexing s) → SubmoduleReindexing s} (h : D c = hUS2 F) (B) (e : ℕ) :
    val D B (teichScale c e) s = F fun i => val D B (selectByRank e i) := (congrFun (val_of_symbol_code h B e) s).trans (slice_self _)
def norm_sq_variation_bounds (M : Interpretation SubmoduleReindexing) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → Environment M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, norm_sq_variation_bounds M Γ fun i => w (i + 1))
def equalityCode (c : depth4 (∀ s, SubmoduleReindexing s) → ℕ) (s : σ) : ℕ := c (relationSymbol fun x y : SubmoduleReindexing s => x = y)
def binaryFunctionSymbol {a b s : σ} (f : SubmoduleReindexing a → SubmoduleReindexing b → SubmoduleReindexing s) : depth4 (∀ s, SubmoduleReindexing s) := hUS2 fun w => f (w 0 a) (w 1 b)
def binaryTermCode (n x y : ℕ) : ℕ := teichScale n (Nat.pair x (Nat.pair y 0))
theorem val_binary_term_code {D : ℕ → depth4 (∀ s, SubmoduleReindexing s)} {c : ℕ} {a b s : σ} {f : SubmoduleReindexing a → SubmoduleReindexing b → SubmoduleReindexing s} (h : D c = binaryFunctionSymbol f) (B) (x y : ℕ) :
    val D B (binaryTermCode c x y) s = f (val D B x a) (val D B y b) := (val_function_symbol h B _).trans (by simp)
def termModel (c : depth4 (∀ s, SubmoduleReindexing s) → ℕ) (t : ℕ → Prop) : Interpretation SubmoduleReindexing where
  T s := Quot fun x y => t (relationCode (equalityCode c s) x y)
  ap f x y := Quot.mk _ (binaryTermCode (c (binaryFunctionSymbol f)) x.out y.out)
  height_bound_of_offdiag a := Quot.mk _ (teichScale (c (hUS2 fun _ => a)) 0)
  progression2 r x y := t (relationCode (c (relationSymbol r)) x.out y.out)
def mk (c : depth4 (∀ s, SubmoduleReindexing s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (termModel c t).T s := Quot.mk _ x
def hKPow (c : depth4 (∀ s, SubmoduleReindexing s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : Environment (termModel c t) Γ := norm_sq_variation_bounds _ Γ fun i => mk c t (selectByRank e i)
def hCastNonneg2 (D : ℕ → depth4 (∀ s, SubmoduleReindexing s)) (B : ∀ s, SubmoduleReindexing s) (Γ : List σ) (e : ℕ) : Environment (hExponentPos SubmoduleReindexing) Γ :=
  norm_sq_variation_bounds (hExponentPos SubmoduleReindexing) Γ fun i => val D B (selectByRank e i)
theorem termModelEnv_pair (c : depth4 (∀ s, SubmoduleReindexing s) → ℕ) (t) (s Γ) (x e : ℕ) : hKPow c t (s :: Γ) (Nat.pair x e) = (mk c t x s, hKPow c t Γ e) := by
  show (mk c t (selectByRank (Nat.pair x e) 0) s, hKPow c t Γ (Nat.pair x e).unpair.2) = _
  rw [decodeArg_pair_zero, Nat.unpair_pair]
omit [∀ s, Nonempty (SubmoduleReindexing s)] in
theorem standardEnv_pair (D : ℕ → depth4 (∀ s, SubmoduleReindexing s)) (B) (s Γ) (x e : ℕ) : hCastNonneg2 D B (s :: Γ) (Nat.pair x e) = (val D B x s, hCastNonneg2 D B Γ e) := by
  show (val D B (selectByRank (Nat.pair x e) 0) s, hCastNonneg2 D B Γ (Nat.pair x e).unpair.2) = _
  rw [decodeArg_pair_zero, Nat.unpair_pair]

omit [∀ s, Nonempty (SubmoduleReindexing s)] in
theorem encode_standard_equality (s : σ) : withinBounds (U := ∀ s, SubmoduleReindexing s) (fun _ _ => True) fun c D B => ∀ x y, atomicTruth D B (relationCode (equalityCode c s) x y) ↔ val D B x s = val D B y s :=
  (withinBounds.sym _).mono (fun _ _ h => h) fun _ _ B h => atomicTruth_relationCode h B

theorem encode_binary_application {a b s : σ} (f : SubmoduleReindexing a → SubmoduleReindexing b → SubmoduleReindexing s) :
    withinBounds (fun c t => ∀ x y, (termModel c t).ap f (mk c t x a) (mk c t y b) = mk c t (binaryTermCode (c (binaryFunctionSymbol f)) x y) s)
      fun c D B => ∀ x y, val D B (binaryTermCode (c (binaryFunctionSymbol f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => binaryTermCode n (selectByRank e i) (selectByRank e j) := fun n i j => primrec_term_code n (primrec_binary_args (primrec_decodeArg i) (primrec_decodeArg j))
  refine ((((withinBounds.sym (binaryFunctionSymbol f)).conj2 ((encode_standard_equality a).conj2 ((encode_standard_equality b).conj2 (encode_standard_equality s)))).horizontalPoints
    (fun c => (Good.relationCode (equalityCode c a) (primrec_decodeArg 0) (primrec_decodeArg 1)).imp_of_const (Good.relationCode (equalityCode c s) (p (c (binaryFunctionSymbol f)) 0 2) (p (c (binaryFunctionSymbol f)) 1 2)))
    fun c D B h e k => ?_).horizontalPoints
    (fun c => (Good.relationCode (equalityCode c b) (primrec_decodeArg 0) (primrec_decodeArg 1)).imp_of_const (Good.relationCode (equalityCode c s) (p (c (binaryFunctionSymbol f)) 2 0) (p (c (binaryFunctionSymbol f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => val_binary_term_code h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [val_binary_term_code h.1, val_binary_term_code h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [val_binary_term_code h.1, val_binary_term_code h.1, (h.2.2.1 _ _).1 k])
  · have h1 := forall_triple_of_encoded (A := fun x x' y => t (relationCode (equalityCode c a) x x') → t (relationCode (equalityCode c s) (binaryTermCode (c (binaryFunctionSymbol f)) x y) (binaryTermCode (c (binaryFunctionSymbol f)) x' y))) h.1.2
    have h2 := forall_triple_of_encoded (A := fun y y' x => t (relationCode (equalityCode c b) y y') → t (relationCode (equalityCode c s) (binaryTermCode (c (binaryFunctionSymbol f)) x y) (binaryTermCode (c (binaryFunctionSymbol f)) x y'))) h.2
    exact (apply_quot_out_eq (fun x => mk c t (binaryTermCode (c (binaryFunctionSymbol f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (apply_quot_out_eq (fun y => mk c t (binaryTermCode (c (binaryFunctionSymbol f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem encode_relation {a b : σ} (r : SubmoduleReindexing a → SubmoduleReindexing b → Prop) :
    withinBounds (fun c t => ∀ x y, (termModel c t).progression2 r (mk c t x a) (mk c t y b) ↔ t (relationCode (c (relationSymbol r)) x y))
      fun c D B => ∀ x y, atomicTruth D B (relationCode (c (relationSymbol r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Good fun e t => t (relationCode n (selectByRank e i) (selectByRank e j)) := fun n i j => .relationCode n (primrec_decodeArg i) (primrec_decodeArg j)
  have q : withinBounds (U := ∀ s, SubmoduleReindexing s) (fun _ _ => True) fun c D B => ∀ x y, atomicTruth D B (relationCode (c (relationSymbol r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (withinBounds.sym _).mono (fun _ _ h => h) fun _ _ B h => atomicTruth_relationCode h B
  refine (((q.conj2 ((encode_standard_equality a).conj2 (encode_standard_equality b))).horizontalPoints
    (fun c => (p (equalityCode c a) 0 1).imp_of_const ((p (c (relationSymbol r)) 0 2).iff (p (c (relationSymbol r)) 1 2))) fun c D B h e k => ?_).horizontalPoints
    (fun c => (p (equalityCode c b) 0 1).imp_of_const ((p (c (relationSymbol r)) 2 0).iff (p (c (relationSymbol r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := forall_triple_of_encoded (A := fun x x' y => t (relationCode (equalityCode c a) x x') → (t (relationCode (c (relationSymbol r)) x y) ↔ t (relationCode (c (relationSymbol r)) x' y))) h.1.2
    have h2 := forall_triple_of_encoded (A := fun y y' x => t (relationCode (equalityCode c b) y y') → (t (relationCode (c (relationSymbol r)) x y) ↔ t (relationCode (c (relationSymbol r)) x y'))) h.2
    exact iff_of_eq ((apply_quot_out_eq (fun x => t (relationCode (c (relationSymbol r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (apply_quot_out_eq (fun y => t (relationCode (c (relationSymbol r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem encode_equality (s : σ) : withinBounds (U := ∀ s, SubmoduleReindexing s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (relationCode (equalityCode c s) x y))
    fun c D B => ∀ x y, atomicTruth D B (relationCode (equalityCode c s) x y) ↔ val D B x s = val D B y s :=
  ((encode_relation fun x y : SubmoduleReindexing s => x = y).horizontalPoints (fun c => Good.relationCode (equalityCode c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem encode_constant {s : σ} (a : SubmoduleReindexing s) : withinBounds (U := ∀ s, SubmoduleReindexing s) (fun _ _ => True) fun c D B => val D B (teichScale (c (hUS2 fun _ => a)) 0) s = a :=
  (withinBounds.sym _).mono (fun _ _ h => h) fun _ _ B h => val_function_symbol h B 0

theorem exists_primrec_term_code {Γ : List σ} {s : σ} {τ : ∀ M : Interpretation SubmoduleReindexing, Environment M Γ → M.T s} (h : AdmissibleSubspaceSequence Γ s τ) : ∃ f : (depth4 (∀ s, SubmoduleReindexing s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ withinBounds (fun c t => ∀ e, τ (termModel c t) (hKPow c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (hExponentPos SubmoduleReindexing) (hCastNonneg2 D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => selectByRank e 0, fun _ => primrec_decodeArg 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | hTLeL s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp primrec_unpair_right,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | height_bound_of_offdiag Γ s a => exact ⟨fun c _ => teichScale (c (hUS2 fun _ => a)) 0, fun _ => .const _,
      (encode_constant a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => binaryTermCode (c (binaryFunctionSymbol g)) (f c e) (f' c e), fun c => primrec_term_code _ (primrec_binary_args (a c) (a' c)),
      ((b.conj2 b').conj2 (encode_binary_application g)).mono (fun c t h e => (congrArg₂ ((termModel c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem exists_oracle_formula_code {Γ : List σ} {φ : ∀ M : Interpretation SubmoduleReindexing, Environment M Γ → Prop} (h : IsFormula Γ φ) : ∃ P : (depth4 (∀ s, SubmoduleReindexing s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, Good (P c)) ∧ withinBounds (fun c t => ∀ e, φ (termModel c t) (hKPow c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (hExponentPos SubmoduleReindexing) (hCastNonneg2 D B Γ e) ↔ P c e (atomicTruth D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := exists_primrec_term_code h
    obtain ⟨f', a', b'⟩ := exists_primrec_term_code h'
    exact ⟨fun c e t => t (relationCode (equalityCode c s) (f c e) (f' c e)), fun c => .relationCode _ (a c) (a' c),
      ((b.conj2 b').conj2 (encode_equality s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | progression2 r h h' =>
    obtain ⟨f, a, b⟩ := exists_primrec_term_code h
    obtain ⟨f', a', b'⟩ := exists_primrec_term_code h'
    exact ⟨fun c e t => t (relationCode (c (relationSymbol r)) (f c e) (f' c e)), fun c => .relationCode _ (a c) (a' c),
      ((b.conj2 b').conj2 (encode_relation r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((termModel c t).progression2 r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).negation, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).conj2 (a' c),
      (b.conj2 b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, SubmoduleReindexing s) → SubmoduleReindexing s, ∀ w, φ (hExponentPos SubmoduleReindexing) (F w, norm_sq_variation_bounds (hExponentPos SubmoduleReindexing) Γ w) → ∀ x : SubmoduleReindexing s, φ (hExponentPos SubmoduleReindexing) (x, norm_sq_variation_bounds (hExponentPos SubmoduleReindexing) Γ w) :=
      ⟨fun w => epsilon fun x : SubmoduleReindexing s => ¬ φ (hExponentPos SubmoduleReindexing) (x, norm_sq_variation_bounds (hExponentPos SubmoduleReindexing) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : SubmoduleReindexing s => ¬ φ (hExponentPos SubmoduleReindexing) (x, norm_sq_variation_bounds (hExponentPos SubmoduleReindexing) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, Good fun e t => P c (Nat.pair (teichScale (c (hUS2 F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (primrec_term_code _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (hExponentPos SubmoduleReindexing) (hCastNonneg2 D B (s :: Γ) e) ↔ P c e (atomicTruth D B)) ∧ D (c (hUS2 F)) = hUS2 F) →
        ∀ e, (∀ x : SubmoduleReindexing s, φ (hExponentPos SubmoduleReindexing) (x, hCastNonneg2 D B Γ e)) ↔ P c (Nat.pair (teichScale (c (hUS2 F)) e) e) (atomicTruth D B) := fun c D B h e => by
      rw [← h.1, standardEnv_pair, val_function_symbol h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.conj2 (withinBounds.sym (hUS2 F))).horizontalPoints (fun c => ((g c).comp primrec_unpair_right).imp_of_const (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [termModelEnv_pair]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [termModelEnv_pair] at this
      exact this
end
end EffectiveCompactness.OracleCoding

namespace EffectiveCompactness
open OracleCoding
theorem computable_bound_principle : ComputableBoundPrinciple := by
  rintro σ SubmoduleReindexing _ n z sc lt badLocus ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := exists_oracle_formula_code hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.conj2 ((encode_binary_application sc).conj2 (encode_constant z))).conj2 ((encode_relation lt).conj2 (encode_relation badLocus))).outputMatrix
  let nm : ℕ → ℕ := fun k => (fun x => binaryTermCode (c (binaryFunctionSymbol sc)) x x)^[k] (teichScale (c (hUS2 fun _ => z)) 0)
  have dominanceTransferBound : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => binaryTermCode (c (binaryFunctionSymbol sc)) x x) .id (.const _)
    ((primrec_term_code _ (primrec_binary_args .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp primrec_unpair_right).conj2 ((a c).comp (.const 0))).conj2 ((Good.relationCode (c (relationSymbol lt)) (dominanceTransferBound.comp primrec_unpair_right) (.const 0)).conj2
    (Good.relationCode (c (relationSymbol badLocus)) (dominanceTransferBound.comp (primrec_decodeArg 0)) (.const 0)))).basis_form_evaluation_consequence fun k t => by
      by_contra hNonzero
      simp only [not_exists, not_not, Nat.unpair_pair, decodeArg_pair_zero] at hNonzero
      obtain ⟨⟨r1, r2, -⟩, hImageEq2, evalFour⟩ := h1 t fun e => (hNonzero e).1.1
      have e : ∀ j, (termModel c t).discriminant_estimates_le_bound z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => binaryTermCode (c (binaryFunctionSymbol sc)) x x) fun x => (termModel c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (termModel c t) ((r1 0).2 (hNonzero 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (hImageEq2 _ _).2 (hNonzero j).2.1
      · rw [e]; exact (evalFour _ _).2 (hNonzero 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (atomicTruth D (slice2 B))
  obtain ⟨hrZeroCond, ⟨r1, r2, hRAux2⟩, hImageEq2, evalFour⟩ := h2 (slice2 B)
  have e : ∀ j, val D (slice2 B) (nm j) n = (hExponentPos SubmoduleReindexing).discriminant_estimates_le_bound z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (slice2 B) x n) (fun x => binaryTermCode (c (binaryFunctionSymbol sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] hRAux2)
  simp only [Nat.unpair_pair, decodeArg_pair_zero] at hn
  refine hn ⟨⟨hrZeroCond j, (r1 0).1 h0⟩, (hImageEq2 _ _).2 ?_, (evalFour _ _).2 ?_⟩
  · rw [e, val_zero2, slice_self]; exact hB j hj
  · rw [e, val_zero2, slice_self]; exact hb
end EffectiveCompactness
