/- Reading edition
Builds block-diagonal products of matrices, vectors, Lie lattices and period domains. It
proves compatibility with dot products, traces, Killing forms, positivity and integral
group actions, yielding a product period-domain datum.
-/

import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TranscendenceData
open Matrix PureShimura2.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev hIdem4 (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def scaledBoxBudget : (SquareMatrix n R × SquareMatrix n' R) →ₐ[R] SquareMatrix (n + n') R := (reindexAlgEquiv R R (hIdem4 n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def hJT {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (hIdem4 n n').symm
theorem block_diag_eq_reindex (p : SquareMatrix n R × SquareMatrix n' R) : scaledBoxBudget R p = reindex (hIdem4 n n') (hIdem4 n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem block_diag_apply_equiv (p : SquareMatrix n R × SquareMatrix n' R) (a b) : scaledBoxBudget R p (hIdem4 n n' a) (hIdem4 n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [block_diag_eq_reindex, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem concat_apply_equiv (a) : hJT x x' (hIdem4 n n' a) = Sum.elim x x' a := by simp only [hJT, Function.comp_apply, Equiv.symm_apply_apply]
theorem vec_ext_of_parts {u v : Fin (n + n') → α} (h : ∀ a, u (hIdem4 n n' (.inl a)) = v (hIdem4 n n' (.inl a)))
    (h' : ∀ a, u (hIdem4 n n' (.inr a)) = v (hIdem4 n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (hIdem4 n n').surjective i
  exacts [h a, h' a]
theorem exists_concat_eq (u : Fin (n + n') → α) : ∃ x x', u = hJT x x' :=
  ⟨fun a => u (hIdem4 n n' (.inl a)), fun a => u (hIdem4 n n' (.inr a)), vec_ext_of_parts (fun _ => by rw [concat_apply_equiv]; rfl) fun _ => by rw [concat_apply_equiv]; rfl⟩
theorem concat_inj_iff : hJT x x' = hJT y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [concat_apply_equiv, Sum.elim_inl] using congrFun h (hIdem4 n n' (.inl a)),
    funext fun a => by simpa only [concat_apply_equiv, Sum.elim_inr] using congrFun h (hIdem4 n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem map_concat_comp (f : α → β) : (fun i => f (hJT x x' i)) = hJT (fun i => f (x i)) fun i => f (x' i) :=
  vec_ext_of_parts (fun _ => by simp only [concat_apply_equiv, Sum.elim_inl]) fun _ => by simp only [concat_apply_equiv, Sum.elim_inr]
end
variable (R) in
def concatLinear : (Vec2 n R × Vec2 n' R) →ₗ[R] Vec2 (n + n') R where
  toFun p := hJT p.1 p.2
  map_add' _ _ := vec_ext_of_parts (fun _ => by simp only [Pi.add_apply, concat_apply_equiv]; rfl) fun _ => by simp only [Pi.add_apply, concat_apply_equiv]; rfl
  map_smul' c p := (map_concat_comp p.1 p.2 (c • ·)).symm
variable (x y : Vec2 n R) (x' y' : Vec2 n' R) (p : SquareMatrix n R × SquareMatrix n' R)
theorem concat_zero : hJT (0 : Vec2 n R) (0 : Vec2 n' R) = 0 := (concatLinear R).map_zero
theorem concat_sub : hJT x x' - hJT y y' = hJT (x - y) (x' - y') := ((concatLinear R).map_sub (x, x') (y, y')).symm
theorem dotProduct_concat : hJT x x' ⬝ᵥ hJT y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (hIdem4 n n').sum_comp, concat_apply_equiv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem block_diag_mulVec_concat : scaledBoxBudget R p *ᵥ hJT x x' = hJT (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine vec_ext_of_parts (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (hIdem4 n n').sum_comp, concat_apply_equiv, block_diag_apply_equiv, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_diag_injective : Function.Injective (scaledBoxBudget R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (hIdem4 n n') (hIdem4 n n')).injective h); Prod.ext e.1 e.2.2.2
theorem det_block_diag : (scaledBoxBudget R p).det = p.1.det * p.2.det := by rw [block_diag_eq_reindex, det_reindex_self, det_fromBlocks_zero₂₁]
theorem trace_blockDiag : (scaledBoxBudget R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (hIdem4 n n').sum_comp, block_diag_apply_equiv, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem block_diag_map2 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (scaledBoxBudget R p).map f = scaledBoxBudget S (p.1.map f, p.2.map f) := by
  rw [block_diag_eq_reindex, block_diag_eq_reindex, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem sum_smul_concat_blocks (M : Fin n → SquareMatrix n R) (M' : Fin n' → SquareMatrix n' R) :
    ∑ k, hJT x x' k • hJT (fun a => scaledBoxBudget R (M a, 0)) (fun b => scaledBoxBudget R (0, M' b)) k = scaledBoxBudget R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (hIdem4 n n').sum_comp, concat_apply_equiv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem blockDiag_column_concat (j) : (fun k => scaledBoxBudget R p k (hIdem4 n n' j)) =
    hJT (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  vec_ext_of_parts (fun _ => by rw [block_diag_apply_equiv, concat_apply_equiv]; rfl) fun _ => by rw [block_diag_apply_equiv, concat_apply_equiv]; rfl
theorem exists_block_of_commute_projector {g : SquareMatrix (n + n') R} (h : g * scaledBoxBudget R (1, 0) = scaledBoxBudget R (1, 0) * g) : ∃ p, g = scaledBoxBudget R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (hIdem4 n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (hIdem4 n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem posDef_blockDiag_iff (p : SquareMatrix n ℝ × SquareMatrix n' ℝ) : (scaledBoxBudget ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (scaledBoxBudget ℝ p)ᴴ = scaledBoxBudget ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [block_diag_eq_reindex, block_diag_eq_reindex, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, block_diag_injective.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [block_diag_mulVec_concat, dotProduct_concat] using h.2 (x := hJT v 0) fun z => e ((concat_inj_iff _ _ _ _).1 (z.trans concat_zero.symm)).1
  · simpa [block_diag_mulVec_concat, dotProduct_concat] using h.2 (x := hJT 0 v) fun z => e ((concat_inj_iff _ _ _ _).1 (z.trans concat_zero.symm)).2
  · obtain ⟨v, w, rfl⟩ := exists_concat_eq u
    rw [block_diag_mulVec_concat, dotProduct_concat]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, concat_zero])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def hPlaceLPos (L : LieLattice2 n) (L' : LieLattice2 n') : LieLattice2 (n + n') where
  c := hJT (fun a => scaledBoxBudget ℤ (L.c a, 0)) fun b => scaledBoxBudget ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (hIdem4 n n').surjective i
    obtain ⟨j, rfl⟩ := (hIdem4 n n').surjective j
    obtain ⟨k, rfl⟩ := (hIdem4 n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [concat_apply_equiv, Sum.elim_inl, Sum.elim_inr, block_diag_apply_equiv] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (hIdem4 n n').surjective i
    obtain ⟨j, rfl⟩ := (hIdem4 n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [concat_apply_equiv, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (blockDiag_column_concat (R := ℤ) (n := n) (n' := n') p j) k, sum_smul_concat_blocks,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : LieLattice2 n} {L' : LieLattice2 n'}
theorem ad_concat : ad (hPlaceLPos L L') R (hJT x x') = scaledBoxBudget R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← sum_smul_concat_blocks]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (map_concat_comp _ _ fun A : SquareMatrix (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [block_diag_map2 _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem killingMatrix_prod : killingMatrix2 (hPlaceLPos L L') R = scaledBoxBudget R (killingMatrix2 L R, killingMatrix2 L' R) := matrix_ext_of_dot_mul_vec fun u v => by
  obtain ⟨a, a', rfl⟩ := exists_concat_eq u
  obtain ⟨b, b', rfl⟩ := exists_concat_eq v
  rw [killing_eq_trace_ad_mul, block_diag_mulVec_concat, dotProduct_concat, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_concat, ad_concat, ← map_mul, trace_blockDiag]
  rfl
theorem concat_mem_periods_iff (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : hJT x x' ∈ periodPoints2 (hPlaceLPos L L') ↔ x ∈ periodPoints2 L ∧ x' ∈ periodPoints2 L' := by
  simp only [periodPoints2, Set.mem_ofPred_eq]
  rw [ad_concat, killingMatrix_prod, ← map_one (scaledBoxBudget ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    block_diag_injective.eq_iff, posDef_blockDiag_iff, Prod.ext_iff]
  exact and_and_and_comm

def prodDatum (D D' : Datum2) : Datum2 := ⟨D.n + D'.n, hPlaceLPos D.L D'.L, hJT D.y₀ D'.y₀, (concat_mem_periods_iff _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : Datum2}
theorem concat_mem_domain_iff (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : hJT x x' ∈ (prodDatum D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : Datum2 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : Datum2 => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : Datum2) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ periodPoints2 D.L, ∀ b ∈ periodPoints2 D'.L, Sum.elim a b ∘ f ∈ periodPoints2 F.L) → hJT x x' ∈ (prodDatum D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (prodDatum D D')).image (fun u : Vec2 (D.n + D'.n) ℝ => fun a => u (hIdem4 _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => concat_apply_equiv _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) u
        have := (concat_mem_periods_iff a b).1 (PrimeFiltrationFamily.mem_period_points_of_mem_domain hu)
        simp only [concat_apply_equiv]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => concat_apply_equiv _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (concatLinear ℝ) (concatLinear ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (concat_mem_periods_iff _ _).2 ⟨PrimeFiltrationFamily.mem_period_points_of_mem_domain hu.1, PrimeFiltrationFamily.mem_period_points_of_mem_domain hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem exists_product_datum2 (D D' : Datum2) : ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨prodDatum D D', hIdem4 _ _, fun _ _ x x' => ad_concat x x', concat_mem_domain_iff⟩

def pair2 (γ : IntGL n) (δ : IntGL n') : IntGL (n + n') := ⟨scaledBoxBudget ℤ (γ.1, δ.1), scaledBoxBudget ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (scaledBoxBudget ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (scaledBoxBudget ℤ)⟩
theorem pair_map_intCast (γ : IntGL n) (δ : IntGL n') : (pair2 γ δ).1.map (Int.cast : ℤ → R) =
    scaledBoxBudget R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := block_diag_map2 _ _ Int.cast_zero
theorem action_pair_concat (γ : IntGL n) (δ : IntGL n') (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : act2 (pair2 γ δ) (hJT x x') = hJT (act2 γ x) (act2 δ x') := by
  rw [act2, pair_map_intCast, block_diag_mulVec_concat]; rfl
theorem pair_congr_one_iff (M : ℕ) (γ : IntGL n) (δ : IntGL n') : sameValueAt M (pair2 γ δ).1 1 ↔ sameValueAt M γ.1 1 ∧ sameValueAt M δ.1 1 := by
  have e : (pair2 γ δ).1 - 1 = scaledBoxBudget ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (scaledBoxBudget ℤ)]; exact (map_sub (scaledBoxBudget ℤ) (γ.1, δ.1) 1).symm
  simp only [sameValueAt, e, (hIdem4 n n').surjective.forall, block_diag_apply_equiv, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem isAut_pair_iff (γ : IntGL D.n) (δ : IntGL D'.n) :
    IsAut2 (prodDatum D D').L (prodDatum D D').y₀ (pair2 γ δ) ↔ IsAut2 D.L D.y₀ γ ∧ IsAut2 D'.L D'.y₀ δ := by
  have m := fun D : Datum2 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, scaledBoxBudget ℤ (γ.1, δ.1) * ad (hPlaceLPos D.L D'.L) ℤ (hJT a b) = ad (hPlaceLPos D.L D'.L) ℤ (scaledBoxBudget ℤ (γ.1, δ.1) *ᵥ hJT a b) * scaledBoxBudget ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_diag_mulVec_concat, ad_concat, ad_concat, ← map_mul, ← map_mul, block_diag_injective.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, hJT a b ∈ act2 (pair2 γ δ) '' (prodDatum D D').X ↔ a ∈ act2 γ '' D.X ∧ b ∈ act2 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) u
      rw [action_pair_concat, concat_inj_iff] at e
      exact ⟨⟨v, ((concat_mem_domain_iff v w).1 hu).1, e.1⟩, w, ((concat_mem_domain_iff v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, hVMem, rfl⟩, w, hw, rfl⟩
      exact ⟨hJT v w, (concat_mem_domain_iff v w).2 ⟨hVMem, hw⟩, action_pair_concat γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (concat_mem_domain_iff a b)
    have hJointMem := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, hJointMem.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨hJointMem.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (concat_mem_domain_iff a b).symm
theorem idempotent_commutes_congruent {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) {ε g g' : SquareMatrix n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : harm L g) (e : g * g' = 1) (c : sameValueAt 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (matrixCentralizer u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, matrixCentralizer, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective hIndexJ (a₁ := matrixCentralizer u) (a₂ := matrixCentralizer v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.ad_mulVec_eq_conj e, (hε _).2, (hg.inv2 e).ad_mulVec_eq_conj e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have hDiffCubeEqSelf : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 hDiffCubeEqSelf
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have hDivisibleAllThreePowers : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, hDiffCubeEqSelf]⟩
  ext i j
  obtain ⟨B, hB⟩ := hDivisibleAllThreePowers (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem mem_congruence_product_iff (lv : F.CanonicalHeights2) {M : ℕ} (h3 : 3 ∣ M) (γ : IntGL (D.n + D'.n)) :
    γ ∈ (prodDatum D D').level2 M ↔ ∃ α ∈ D.level2 M, ∃ β ∈ D'.level2 M, γ = pair2 α β := by
  have k : ∀ α β, pair2 α β ∈ (prodDatum D D').level2 M ↔ α ∈ D.level2 M ∧ β ∈ D'.level2 M := fun α β =>
    (((lv (prodDatum D D') M).1 _).trans ((and_congr (isAut_pair_iff α β) (pair_congr_one_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : IntGL (D.n + D'.n), γ ∈ (prodDatum D D').level2 M → ∃ p, γ.1 = scaledBoxBudget ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (prodDatum D D') M).1 γ).1 h
    refine exists_block_of_commute_projector (idempotent_commutes_congruent (L := hPlaceLPos D.L D'.L) (prodDatum D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := exists_concat_eq u
    simp only [block_diag_mulVec_concat, ad_concat, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((prodDatum D D').level2 M).inv_mem h)
  have e1 : p * q = 1 := block_diag_injective (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_diag_injective (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = pair2 ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end PureShimura2.TranscendenceData
