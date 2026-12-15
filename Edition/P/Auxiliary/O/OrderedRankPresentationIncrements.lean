/- Reading edition
Orders rank presentations by triangular morphisms, defines augmented and base ranks of
block presentations, and proves the resulting rank increment vanishes at zero, is
submultiplicative, and is block additive.
-/

module

public import P.Auxiliary.T.TaggedRankMonotonicityLemmas

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization

structure RankPresentation (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure RankPresentation.Morphism (τ τ' : RankPresentation C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem ordered_support_mul {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem ordered_support_one [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem RankPresentation.exists_morphism_refl (τ : RankPresentation C R) : ∃ f g, τ.Morphism τ f g := by
  classical
  exact ⟨1, 1, ordered_support_one, ordered_support_one, vecMul_one _, by simp⟩

theorem RankPresentation.exists_morphism_trans (τ τ' τ'' : RankPresentation C R) (h : ∃ f g, τ.Morphism τ' f g)
    (h' : ∃ f g, τ'.Morphism τ'' f g) : ∃ f g, τ.Morphism τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, ordered_support_mul b.col a.col, ordered_support_mul b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (RankPresentation C R) where
  le τ τ' := ∃ f g, τ.Morphism τ' f g
  le_refl := RankPresentation.exists_morphism_refl
  le_trans := RankPresentation.exists_morphism_trans

theorem RankPresentation.exists_morphism_top (τ : RankPresentation C R) : ∃ f g, τ.Morphism ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (RankPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := RankPresentation.exists_morphism_top

variable (r : OrderedMatrixRank C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def localPairing (τ : ι → RankPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def outputMatrix (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def base_proof (τ : ι → RankPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (localPairing τ)
def presentationRank (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (localPairing τ) (outputMatrix τ t))

theorem base_rank_le_augmented_rank (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : base_proof r τ ≤ presentationRank r τ t :=
  rank_le_from_rows r _ _ _ _ _

theorem augmented_rank_zero_le_base (τ : ι → RankPresentation C R) : presentationRank r τ (0 : Matrix κ ι ℚ) ≤ base_proof r τ := by
  classical
  have e : fromRows (localPairing τ) (outputMatrix τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * localPairing τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [outputMatrix]
  rw [presentationRank, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem augmented_rank_mul_le_right (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    presentationRank r τ (s * t) ≤ presentationRank r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (localPairing τ) (outputMatrix τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (localPairing τ) (outputMatrix τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, outputMatrix, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [presentationRank, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem augmented_rank_mul_add_base_le (σ : κ → RankPresentation C R) (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    presentationRank r τ (s * t) + base_proof r σ ≤ base_proof r τ + presentationRank r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).Morphism (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : outputMatrix σ s * F = outputMatrix τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [outputMatrix, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : localPairing σ * F = G * localPairing τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [localPairing, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [presentationRank, presentationRank, base_proof, base_proof, ← hout]
  refine stacked_rank_le_of_commuting_square r Prod.snd (outputMatrix σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem constraint_matrix_sum_apply (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    localPairing (Sum.elim τ τ') x y =
      fromBlocks (localPairing τ) 0 0 (localPairing τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [localPairing] <;>
    split_ifs <;> simp_all

theorem base_rank_sum (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) :
    base_proof r (Sum.elim τ τ') = base_proof r τ + base_proof r τ' := by
  refine (rank_congr_equiv r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (constraint_matrix_sum_apply τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem augmented_rank_upper_block_eq (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : presentationRank r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (localPairing τ) (outputMatrix τ t))
          (fromRows 0 (outputMatrix τ' w)) 0 (fromRows (localPairing τ') (outputMatrix τ' t'))) := by
  refine rank_congr_equiv r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [localPairing, outputMatrix] <;> split_ifs <;> simp_all

theorem augmented_rank_block_bounds (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    presentationRank r (Sum.elim τ τ') (fromBlocks t 0 0 t') = presentationRank r τ t + presentationRank r τ' t' ∧
      presentationRank r τ t + presentationRank r τ' t' ≤ presentationRank r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (outputMatrix τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [outputMatrix]
  rw [augmented_rank_upper_block_eq, augmented_rank_upper_block_eq, h0]
  exact r.block _ _ _ _ _ _ _

def residueCount (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := presentationRank r τ t - base_proof r τ

theorem coe_rank_increment (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) :
    (residueCount r τ t : ℝ) = presentationRank r τ t - base_proof r τ :=
  NNReal.coe_sub (base_rank_le_augmented_rank r τ t)

theorem rank_increment_zero (τ : ι → RankPresentation C R) : residueCount r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (augmented_rank_zero_le_base r τ)

theorem rank_mul_le_both2 (σ : κ → RankPresentation C R) (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    residueCount r τ (s * t) ≤ residueCount r σ s ∧ residueCount r τ (s * t) ≤ residueCount r τ t := by
  have h1 := NNReal.coe_le_coe.2 (augmented_rank_mul_add_base_le r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (augmented_rank_mul_le_right r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [coe_rank_increment, coe_rank_increment] <;> linarith

theorem rank_increment_block_bounds (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    residueCount r (Sum.elim τ τ') (fromBlocks t 0 0 t') = residueCount r τ t + residueCount r τ' t' ∧
      residueCount r τ t + residueCount r τ' t' ≤ residueCount r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := augmented_rank_block_bounds r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (base_rank_sum r τ τ')
  have hCoeEq := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb hCoeEq h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, coe_rank_increment] <;> linarith

def presentationGradedRank : GradedRankFunction ℚ (RankPresentation C R) where
  rk _ τ t := residueCount r τ t
  rank_zero3 _ τ := rank_increment_zero r τ
  rank_comp _ σ τ s t _ h := rank_mul_le_both2 r σ τ s t h
  transfer13 _ _ τ τ' t t' w _ _ _ := rank_increment_block_bounds r τ τ' t t' w

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
