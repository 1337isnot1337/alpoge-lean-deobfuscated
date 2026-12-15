/- Reading edition
Develops block-diagonal matrices and concatenated vectors along an index equivalence,
proving algebraic identities, determinant and inverse formulas, and showing that adjoint,
domain, automorphism and congruence structures of a product datum split into factors.
-/

import P.PureShimura.P.ProductOfPeriodDomains
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.isChartPlace
open Matrix PureShimura2.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def scaledBoxBudget : (SquareMatrix n R × SquareMatrix n' R) →ₐ[R] SquareMatrix m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def hJT {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem block_diag_eq_reindex (p : SquareMatrix n R × SquareMatrix n' R) : scaledBoxBudget R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem block_diag_apply_equiv (p : SquareMatrix n R × SquareMatrix n' R) (a b) : scaledBoxBudget R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [block_diag_eq_reindex, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem concat_apply_equiv (a) : hJT e x x' (e a) = Sum.elim x x' a := by simp only [hJT, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem vec_ext_of_parts {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem concat_left_part : (fun i => hJT e x x' (e (.inl i))) = x := funext fun _ => concat_apply_equiv _ _ _
theorem concat_right_part : (fun i => hJT e x x' (e (.inr i))) = x' := funext fun _ => concat_apply_equiv _ _ _
variable (e) in
theorem exists_concat_eq (u : Fin m → α) : ∃ x x', u = hJT e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), vec_ext_of_parts e (fun _ => by rw [concat_apply_equiv]; rfl) fun _ => by rw [concat_apply_equiv]; rfl⟩
theorem concat_inj_iff : hJT e x x' = hJT e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← concat_left_part (e := e) x x', h, concat_left_part], by rw [← concat_right_part (e := e) x x', h, concat_right_part]⟩, fun h => by rw [h.1, h.2]⟩
theorem map_concat_comp (f : α → β) : (fun i => f (hJT e x x' i)) = hJT e (fun i => f (x i)) fun i => f (x' i) :=
  vec_ext_of_parts e (fun _ => by simp only [concat_apply_equiv, Sum.elim_inl]) fun _ => by simp only [concat_apply_equiv, Sum.elim_inr]
end
variable (e R) in
def concatLinear : (Vec2 n R × Vec2 n' R) →ₗ[R] Vec2 m R where
  toFun p := hJT e p.1 p.2
  map_add' _ _ := vec_ext_of_parts e (fun _ => by simp only [Pi.add_apply, concat_apply_equiv]; rfl) fun _ => by simp only [Pi.add_apply, concat_apply_equiv]; rfl
  map_smul' c p := (map_concat_comp p.1 p.2 (c • ·)).symm
section
variable (x y : Vec2 n R) (x' y' : Vec2 n' R) (p : SquareMatrix n R × SquareMatrix n' R)
theorem concat_zero : hJT e (0 : Vec2 n R) (0 : Vec2 n' R) = 0 := (concatLinear R e).map_zero
theorem concat_add : hJT e x x' + hJT e y y' = hJT e (x + y) (x' + y') := ((concatLinear R e).map_add (x, x') (y, y')).symm
theorem concat_sub : hJT e x x' - hJT e y y' = hJT e (x - y) (x' - y') := ((concatLinear R e).map_sub (x, x') (y, y')).symm
theorem smul_concat (c : R) : c • hJT e x x' = hJT e (c • x) (c • x') := ((concatLinear R e).map_smul c (x, x')).symm
theorem block_diag_mulVec_concat : scaledBoxBudget R e p *ᵥ hJT e x x' = hJT e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine vec_ext_of_parts e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, concat_apply_equiv, block_diag_apply_equiv, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_diag_injective : Function.Injective (scaledBoxBudget R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem det_block_diag : (scaledBoxBudget R e p).det = p.1.det * p.2.det := by rw [block_diag_eq_reindex, det_reindex_self, det_fromBlocks_zero₂₁]
theorem block_diag_map2 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (scaledBoxBudget R e p).map f = scaledBoxBudget S e (p.1.map f, p.2.map f) := by
  rw [block_diag_eq_reindex, block_diag_eq_reindex, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem exists_block_of_commute_projector {g : SquareMatrix m R} (h : g * scaledBoxBudget R e (1, 0) = scaledBoxBudget R e (1, 0) * g) : ∃ p, g = scaledBoxBudget R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem inv_block_diag {A : SquareMatrix n ℂ} {B : SquareMatrix n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (scaledBoxBudget ℂ e (A, B))⁻¹ = scaledBoxBudget ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (scaledBoxBudget ℂ e))
theorem realOp_concat (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : permutationTags (hJT e x x') = hJT e (permutationTags x) (permutationTags x') := map_concat_comp x x' fun t : ℝ => (t : ℂ)
theorem cast_concat (x : Vec2 n ℚ) (x' : Vec2 n' ℚ) : countable_algebraicClosure_rat (hJT e x x') = hJT e (countable_algebraicClosure_rat x) (countable_algebraicClosure_rat x') := map_concat_comp x x' fun t : ℚ => (t : ℝ)
theorem cast_append (x : Vec2 n ℤ) (x' : Vec2 n' ℤ) : matrixCentralizer (hJT e x x') = hJT e (matrixCentralizer x) (matrixCentralizer x') := map_concat_comp x x' fun t : ℤ => (t : ℚ)
theorem congr_block_diag_iff (M : ℕ) (p q : SquareMatrix n ℤ × SquareMatrix n' ℤ) : sameValueAt M (scaledBoxBudget ℤ e p) (scaledBoxBudget ℤ e q) ↔ sameValueAt M p.1 q.1 ∧ sameValueAt M p.2 q.2 := by
  simp only [sameValueAt, ← map_sub, e.surjective.forall, block_diag_apply_equiv, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def pair2 (γ : IntGL n) (δ : IntGL n') : IntGL m := ⟨scaledBoxBudget ℤ e (γ.1, δ.1), scaledBoxBudget ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (scaledBoxBudget ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (scaledBoxBudget ℤ e)⟩
theorem pair_map_intCast (γ : IntGL n) (δ : IntGL n') : (pair2 e γ δ).1.map (Int.cast : ℤ → R) =
    scaledBoxBudget R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := block_diag_map2 _ _ Int.cast_zero
theorem action_pair_concat (γ : IntGL n) (δ : IntGL n') (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : act2 (pair2 e γ δ) (hJT e x x') = hJT e (act2 γ x) (act2 δ x') := by
  rw [act2, pair_map_intCast, block_diag_mulVec_concat]; rfl
theorem pair_congr_one_iff (M : ℕ) (γ : IntGL n) (δ : IntGL n') : sameValueAt M (pair2 e γ δ).1 1 ↔ sameValueAt M γ.1 1 ∧ sameValueAt M δ.1 1 := by
  rw [← map_one (scaledBoxBudget ℤ e)]; exact congr_block_diag_iff M _ _
theorem one_add_norm_concat_le (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : 1 + ‖hJT e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖hJT e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [concat_apply_equiv]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [concat_apply_equiv]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem differentiable_concat : Differentiable ℂ fun p : Vec2 n ℂ × Vec2 n' ℂ => hJT e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (concatLinear ℂ e)).differentiable

end PureShimura2.LinearGroup.isChartPlace
namespace PureShimura2.LinearGroup.isChartPlace
open Matrix PureShimura2.L
open PureShimura2.TranscendenceData (base_point_mem_domain)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem baseChangePointMap_eq {α : Type} (x : Vec2 D.n α) (x' : Vec2 D'.n α) : prob e x x' = hJT e x x' := rfl
theorem shifted_product_eq_block_diag (A : SquareMatrix D.n R) (B : SquareMatrix D'.n R) : shiftedVertexProduct e A B = scaledBoxBudget R e (A, B) := rfl
variable (h : IsProductDatum e)
include h
theorem ad_concat (x : Vec2 D.n R) (x' : Vec2 D'.n R) : ad E.L R (hJT e x x') = scaledBoxBudget R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem ad_concat_mulVec (x y : Vec2 D.n R) (x' y' : Vec2 D'.n R) :
    ad E.L R (hJT e x x') *ᵥ hJT e y y' = hJT e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [ad_concat h, block_diag_mulVec_concat]
theorem concat_mem_domain_iff (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : hJT e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem base_point_concat : E.y₀ = hJT e D.y₀ D'.y₀ := h.2.2
theorem isAut_pair_iff (γ : IntGL D.n) (δ : IntGL D'.n) :
    IsAut2 E.L E.y₀ (pair2 e γ δ) ↔ IsAut2 D.L D.y₀ γ ∧ IsAut2 D'.L D'.y₀ δ := by
  have k : ∀ a b, scaledBoxBudget ℤ e (γ.1, δ.1) * ad E.L ℤ (hJT e a b) = ad E.L ℤ (scaledBoxBudget ℤ e (γ.1, δ.1) *ᵥ hJT e a b) * scaledBoxBudget ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_diag_mulVec_concat, ad_concat h, ad_concat h, ← map_mul, ← map_mul, block_diag_injective.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, hJT e a b ∈ act2 (pair2 e γ δ) '' E.X ↔ a ∈ act2 γ '' D.X ∧ b ∈ act2 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := exists_concat_eq e u
      rw [action_pair_concat, concat_inj_iff] at q
      exact ⟨⟨v, ((concat_mem_domain_iff h v w).1 hu).1, q.1⟩, w, ((concat_mem_domain_iff h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, hv, rfl⟩, w, hw, rfl⟩
      exact ⟨hJT e v w, (concat_mem_domain_iff h v w).2 ⟨hv, hw⟩, action_pair_concat γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (concat_mem_domain_iff h a b)
    have hPair := (j _ _).2 ⟨base_point_mem_domain D, base_point_mem_domain D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, hPair.2⟩).1, fun s => ((j a _).2 ⟨s, base_point_mem_domain D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨hPair.1, s⟩).2, fun s => ((j _ b).2 ⟨base_point_mem_domain D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (concat_mem_domain_iff h a b).symm
theorem mem_congruence_product_iff (lv : F.CanonicalHeights2) {M : ℕ} (h3 : 3 ∣ M) (γ : IntGL E.n) :
    γ ∈ E.level2 M ↔ ∃ α ∈ D.level2 M, ∃ β ∈ D'.level2 M, γ = pair2 e α β := by
  have k : ∀ α β, pair2 e α β ∈ E.level2 M ↔ α ∈ D.level2 M ∧ β ∈ D'.level2 M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (isAut_pair_iff h α β) (pair_congr_one_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : IntGL E.n, γ ∈ E.level2 M → ∃ p, γ.1 = scaledBoxBudget ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine exists_block_of_commute_projector (TranscendenceData.idempotent_commutes_congruent (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := exists_concat_eq e u
    simp only [block_diag_mulVec_concat, ad_concat h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.level2 M).inv_mem t)
  have e1 : p * q = 1 := block_diag_injective (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_diag_injective (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = pair2 e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem adjoint_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : E.complexAdjoint (hJT e x x') = scaledBoxBudget ℂ e (D.complexAdjoint x, D'.complexAdjoint x') :=
  (congrArg (ad E.L ℂ) (realOp_concat x x')).trans (ad_concat h _ _)
theorem pm_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : E.pm (hJT e x x') = scaledBoxBudget ℂ e (D.pm x, D'.pm x') := by
  rw [Datum2.pm, adjoint_concat h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem combo_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : E.bracket2 (hJT e x x') = scaledBoxBudget ℂ e (D.bracket2 x, D'.bracket2 x') := by
  rw [Datum2.bracket2, adjoint_concat h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem e2_concat (x : Vec2 D.n ℂ) (x' : Vec2 D'.n ℂ) : E.e2 (hJT e x x') = scaledBoxBudget ℂ e (D.e2 x, D'.e2 x') := by
  rw [Datum2.e2, ad_concat h, ← map_pow, ← map_smul, ← map_one (scaledBoxBudget ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.BoundedFrobeniusPrime) {y x : Vec2 D.n ℝ} {y' x' : Vec2 D'.n ℝ}
include ch
theorem co_concat (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (hJT e y y') (hJT e x x') = hJT e (D.co y x) (D'.co y' x') := by
  have i := inv_block_diag (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [Datum2.co, pm_concat h, pm_concat h, realOp_concat, ← map_one (scaledBoxBudget ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (scaledBoxBudget ℂ e (D.pm x, D'.pm x') *ᵥ hJT e (permutationTags y) (permutationTags y')))) i).trans ?_
  rw [block_diag_mulVec_concat, block_diag_mulVec_concat, smul_concat]; rfl
theorem co_base_concat (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (hJT e x x') = hJT e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [base_point_concat h]; exact co_concat h ch (base_point_mem_domain D) b (base_point_mem_domain D') b'
theorem point_map_block_diag_concat (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : SquareMatrix D.n ℂ) (g' : SquareMatrix D'.n ℂ) :
    E.idx5 (scaledBoxBudget ℂ e (g, g')) (hJT e x x') = D.idx5 g x * D'.idx5 g' x' := by
  rw [Datum2.idx5, co_base_concat h ch b b', e2_concat h, base_point_concat h, combo_concat h, ← map_one (scaledBoxBudget ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, det_block_diag]; rfl
omit h ch
theorem posDef_succ_smul_sub_of_form_le : ProductDatumExists := fun D D' => ⟨TranscendenceData.prodDatum D D', TranscendenceData.hIdem4 _ _, fun _ _ x x' => TranscendenceData.ad_concat x x', TranscendenceData.concat_mem_domain_iff, rfl⟩
theorem integerLogHeight (ch : N.BoundedFrobeniusPrime) (lv : F.CanonicalHeights2) : productCompat := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (mem_congruence_product_iff h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨pair2 e a b, rfl⟩,
    fun _ b _ b' => ⟨co_base_concat h ch b b', point_map_block_diag_concat h ch b b'⟩⟩

end PureShimura2.LinearGroup.isChartPlace
