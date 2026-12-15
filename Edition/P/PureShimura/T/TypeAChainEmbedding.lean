/- Reading edition
For a type A chain of simple roots, builds partial sum vectors, elementary shift matrices
and a block coefficient map, showing they embed matrix units and transvections into the
shift matrix algebra.
-/

import P.PureShimura.C.CanonicalHeightsForCartanModels
import P.PureShimura.C.CayleyTypeRationalUnipotents
import P.PureShimura.M.MinorsUnderAdjacentTransvections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def prefixIndicator (k : Fin (n + 1)) : IntVector r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def selectCoordinateBlock (m : IntVector r) : Finset (Fin (n + 1)) := {k | ∃ l, prefixIndicator g k ⬝ᵥ wt A ϖ m < prefixIndicator g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def shiftMatrix2 (a b : Fin (n + 1)) : weights5 s := of fun p q => if q.1 = p.1 + (prefixIndicator g b - prefixIndicator g a) then 1 else 0
variable (s g) in
def mulSpec (m : IntVector r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + prefixIndicator g k then 1 else 0
variable (A ϖ s g) in
def productCoeff {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then minorDet3 x (selectCoordinateBlock A ϖ g p) (selectCoordinateBlock A ϖ g q) else 0
theorem chainVec_zero : prefixIndicator g 0 = 0 := by simp [prefixIndicator]
theorem chainVec_succ_sub (i : Fin n) : prefixIndicator g i.succ - prefixIndicator g i.castSucc = Pi.single (g i) 1 := by
  rw [prefixIndicator, prefixIndicator, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem chainVec_diff_off_image : ∀ j ∉ univ.image g, (prefixIndicator g b - prefixIndicator g a) j = 0 := fun j h => by
  simp [prefixIndicator, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem selectBlock_congr {m m' : IntVector r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : selectCoordinateBlock A ϖ g m = selectCoordinateBlock A ϖ g m' := by
  simp only [selectCoordinateBlock, prefixIndicator, sum_dotProduct, single_dotProduct, h]
theorem elementary_transpose : (shiftMatrix2 s g a b)ᵀ = shiftMatrix2 s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem elementary_mul_diagonal {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (prefixIndicator g b - prefixIndicator g a) → d q = d' p) :
    shiftMatrix2 s g a b * diagonal d = diagonal d' * shiftMatrix2 s g a b := mul_diagonal_eq_diagonal_mul fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : WeightStringData A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem shift_single_eq_elementary (i : Fin n) : translationSum A ϖ s col (Pi.single (g i) 1) = shiftMatrix2 s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.shift_single_apply, shiftMatrix2, chainVec_succ_sub]; rfl
theorem elementary_mem_span_sq_zero (h : Adjacent a b) : shiftMatrix2 s g a b ∈ mul_supported A ϖ s col (univ.image g) ∧ shiftMatrix2 s g a b * shiftMatrix2 s g a b = 0 := by
  have e := fun i => w.isAlgebraicOverCoords_single (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact shift_single_eq_elementary w i ▸ ⟨shiftedX_mem_mulSupported (e i), (w.shift_mul_transpose_projections (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← elementary_transpose, ← transpose_mul, ← shift_single_eq_elementary w i, (w.shift_mul_transpose_projections (e i)).2.2]
    exact ⟨w.shift_transpose_mem_span (e i), rfl⟩
theorem centralizer_of_commute_elementary {C : weights5 s} (h : ∀ a b, a ≠ b → C * shiftMatrix2 s g a b = shiftMatrix2 s g a b * C) : fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.exists_local_minimal_denominator.2 (commutatorComap C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [shift_single_eq_elementary w, elementary_transpose]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem chainVec_cartan_pairing (k l : Fin (n + 1)) : prefixIndicator g k ⬝ᵥ A *ᵥ prefixIndicator g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [chainVec_zero, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (chainVec_succ_sub i), add_dotProduct, ih, w.dotProduct_mulVec_symm5]
    clear ih
    induction l using Fin.induction with
    | zero => simp [chainVec_zero]
    | succ j ih =>
      rw [eq_add_of_sub_eq (chainVec_succ_sub j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem chainVec_diff_isRoot (h : a ≠ b) : firstRadius A (univ.image g) (prefixIndicator g b - prefixIndicator g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, chainVec_cartan_pairing w c]; grind, chainVec_diff_off_image⟩
theorem dot_weight_sub_eq (h : m ∈ s) (a b : Fin (n + 1)) : prefixIndicator g b ⬝ᵥ wt A ϖ m - prefixIndicator g a ⬝ᵥ wt A ϖ m =
    (if a ∈ selectCoordinateBlock A ϖ g m then 1 else 0) - if b ∈ selectCoordinateBlock A ϖ g m then 1 else 0 := by
  have k : ∀ a b, prefixIndicator g b ⬝ᵥ wt A ϖ m - prefixIndicator g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (chainVec_diff_isRoot w c e) h).2.2
  simp only [selectCoordinateBlock, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem weight_eq_indicator_diff (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ selectCoordinateBlock A ϖ g m then 1 else 0) - if i.succ ∈ selectCoordinateBlock A ϖ g m then 1 else 0 := by
  rw [← dot_weight_sub_eq w c h, ← sub_dotProduct, chainVec_succ_sub, single_dotProduct, one_mul]
theorem shift_mem_iff2 (h : m ∈ s) (e : a ≠ b) : m + (prefixIndicator g b - prefixIndicator g a) ∈ s ↔ a ∈ selectCoordinateBlock A ϖ g m ∧ b ∉ selectCoordinateBlock A ϖ g m := by
  rw [(w.up (chainVec_diff_isRoot w c e) h).1, sub_dotProduct, dot_weight_sub_eq w c h]
  grind
theorem selectCoordinateBlock_shift (h : m ∈ s) (e : a ≠ b) (h' : m + (prefixIndicator g b - prefixIndicator g a) ∈ s) :
    selectCoordinateBlock A ϖ g (m + (prefixIndicator g b - prefixIndicator g a)) = insert b ((selectCoordinateBlock A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (shift_mem_iff2 w c h e).1 h'
  have a2 := (shift_mem_iff2 w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := dot_weight_sub_eq w c h' k a
  have hAuxEstimate := dot_weight_sub_eq w c h k a
  simp only [w.weight_add2, mulVec_sub, dotProduct_sub, chainVec_cartan_pairing w c] at a3
  grind
theorem singleton_block_translate (h : m ∈ s) (e : selectCoordinateBlock A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (prefixIndicator g b - prefixIndicator g a) ∈ s ∧ selectCoordinateBlock A ϖ g (m + (prefixIndicator g b - prefixIndicator g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (shift_mem_iff2 w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [selectCoordinateBlock_shift w c h q this, e]⟩
theorem productCoeff_one2 : productCoeff A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [productCoeff, of_apply, combinedGeneratorSystem_one, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.eq_zero_of_support_kernel2 (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [weight_eq_indicator_diff w c p.2, weight_eq_indicator_diff w c q.2, h.2] using (w.dyadicScale (v := Pi.single (g i) 1) q p).symm
theorem productCoeff_mul_transvection (h : Adjacent a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    productCoeff A ϖ s g (x * transvection a b t) = productCoeff A ϖ s g x * (1 + t • shiftMatrix2 s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [Adjacent] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← elementary_transpose, mul_apply]
  simp only [productCoeff, of_apply, minor_mul_transvection_adjacent h, ← shift_mem_iff2 w c q.2 e, transpose_apply, shiftMatrix2]
  by_cases u : q.1 + (prefixIndicator g a - prefixIndicator g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), selectCoordinateBlock_shift w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, chainVec_diff_off_image, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : selectCoordinateBlock A ϖ g m = {0})
include h e
theorem standardProductBasis (k : Fin (n + 1)) : m + prefixIndicator g k ∈ s ∧ selectCoordinateBlock A ϖ g (m + prefixIndicator g k) = {k} := by simpa [chainVec_zero] using singleton_block_translate w c h e k
theorem mul_columnMatrix_apply {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * mulSpec s g m) i k = M i ⟨_, (standardProductBasis w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (standardProductBasis w c h e k).1⟩ (fun k _ n => by simp [mulSpec, mt Subtype.ext n]) (by simp)]
  simp [mulSpec]
theorem firstMomentMatrix : (mulSpec s g m)ᵀ * mulSpec s g m = 1 := Matrix.ext fun k l => (mul_columnMatrix_apply w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((standardProductBasis w c h e k).2.symm.trans ((congrArg _ u.symm).trans (standardProductBasis w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem RepSubgroupConjAndIndex (u : a ≠ b) : shiftMatrix2 s g a b * mulSpec s g m = mulSpec s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [mul_columnMatrix_apply w c h e, shiftMatrix2, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((standardProductBasis w c h e l).2 ▸ ((shift_mem_iff2 w c (standardProductBasis w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + prefixIndicator g l = _ from z, add_assoc]

end PureShimura2.LieFrameReduction
