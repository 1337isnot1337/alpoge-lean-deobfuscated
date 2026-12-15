/- Reading edition
Studies the radius of compatibility data and the reachability preorder, proving closure
under multiplication, scaling, reflection and pairing, basis equivalences, expectation
identities, and existence of limiting tagged rank forms along ultrafilters.
-/

module

public import P.Auxiliary.W.WeightedTensorExponentialBoundsPart2
public import P.Auxiliary.T.TaggedMatrixRankRealizations
import P.Auxiliary.T.TaggedMatrixLimitPropertiesPart2
import P.Auxiliary.T.TaggedReflectionAndScalingPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace Compatibility
section
theorem radius_nonneg (e : Compatibility A) : 0 ≤ e.radius2 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_radius (e : Compatibility A) (l) : ‖e.d l‖ ≤ e.radius2 := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem radius_mul (e : Compatibility A) (e' : Compatibility B) : (e.mul e').radius2 = max e.radius2 e'.radius2 := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (norm_le_radius e l).trans (le_max_left _ _),
    fun l => (norm_le_radius e' l).trans (le_max_right _ _)⟩) ((radius_nonneg e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => norm_le_radius (e.mul e') (.inl l)) (radius_nonneg _))
      (Real.iSup_le (fun l => norm_le_radius (e.mul e') (.inr l)) (radius_nonneg _)))
theorem radius_stack_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Compatibility (A p)) : (stack e).radius2 ≤ ∑ p, (e
    p).radius2 := by
  have h0 : ∀ p, 0 ≤ (e p).radius2 := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).radius2 := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).radius2) (fun p _ => h0 p) (mem_univ l.1))
theorem radius_scale (e : Compatibility A) {t : ℝ} (ht : 0 ≤ t) : (e.scale_transfer_props t).radius2 = t * e.radius2 := by
  simp only [radius2, scale_transfer_props, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem radius_reflect (e : Compatibility A) : e.reflect2.radius2 = e.radius2 := by simp [radius2, reflect2, reflectY,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem directions_included_refl (e : Compatibility A) : e.CompatibilityConditions e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem loc_refl (e : Compatibility A) : e.Loc e :=
  Loc.of_weighted_pullback id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem directions_included_mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.CompatibilityConditions e') (h' : f.CompatibilityConditions f') :
    (e.mul f).CompatibilityConditions (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem loc_mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    mul_mem_local_kernel_monoid (local_kernel_pullback hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (local_kernel_pullback hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((sum_mul_sum_index_functions (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [upper_stack_mul, upper_stack_mul]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem Reaches.refl2 (e : Compatibility A) : e.Reaches e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem Reaches.trans {e e' e'' : Compatibility A} (h : e.Reaches e') (h' : e'.Reaches e'') : e.Reaches e'' :=
    Relation.ReflTransGen.trans h h'
theorem Reaches.of_local_factorization {e e' : Compatibility A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.UpperStack z ≤ e'.UpperStack fun l => r l (z (h l))) : e.Reaches e' := by
  refine .single (forward_step_iff_directions_and_loc.2 ⟨hn, Loc.of_weighted_pullback (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact prod_mem_local_kernel_monoid _ fun l _ => DependsOnLabel.mem_hom_iff_intertwines (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem Reaches.comap2 {e e' : Compatibility A} (h : e.Reaches e') (f : B → A) : (e.comap2 f).Reaches (e'.comap2 f) :=
    h.lift (·.comap2 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem Reaches.up {e e' : Compatibility A} (h : e.Reaches e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Reaches (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [upper_stack_up] using hw ω x x' h1 h2⟩).trans (.single (forward_step_iff_directions_and_loc.2 ⟨directions_included_refl _, Loc.of_weighted_pullback id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (upper_stack_up e' c x).trans_le ((by linarith : e'.UpperStack x + c ≤ e'.UpperStack x + c').trans_eq
            (upper_stack_up e' c' x).symm)⟩))
theorem Reaches.mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.Reaches e') (h' : f.Reaches f') : (e.mul f).Reaches
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨directions_included_mul ho (directions_included_refl f), loc_mul hl
    (loc_refl f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨directions_included_mul (directions_included_refl e') ho, loc_mul (loc_refl e') hl⟩)
theorem Reaches.reflect2 {e e' : Compatibility A} (h : e.Reaches e') : e.reflect2.Reaches e'.reflect2 := h.lift (·.reflect2) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg reflectY h).trans reflect_plane_zero) fun ⟨l', h⟩ => ⟨l', congrArg reflectY h⟩, K,
      local_kernel_pullback hK reflectY id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem Reaches.scale_transfer_props {e e' : Compatibility A} (h : e.Reaches e') {t : ℝ} (ht : 0 ≤ t) : (e.scale_transfer_props t).Reaches (e'.scale_transfer_props t)
    := h.lift (·.scale_transfer_props t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      local_kernel_pullback hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (upper_stack_scale e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (upper_stack_scale e₂ t x').symm)⟩

private theorem eqv_identity_of_indicator (e : Compatibility A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.UpperStack x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = ratIndicator (φ x = ω)) : e.IsBasis2 := by
  refine ⟨.single (forward_step_iff_directions_and_loc.2 ⟨fun l => .inl (hd l), Loc.of_weighted_pullback (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [UpperStack, basis2]⟩),
    .single (forward_step_iff_directions_and_loc.2 ⟨fun _ => .inl rfl, Loc.of_weighted_pullback (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [UpperStack, basis2]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, basis2])]
  · rw [hz () (by simp [hd, basis2])]

theorem identity_mul_eqv_identity : ((basis2 A).mul (basis2 B)).IsBasis2 := eqv_identity_of_indicator _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [UpperStack]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, basis2])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = ratIndicator ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, basis2, ratIndicator, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem identity_stack_eqv_identity {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (stack fun p => basis2 (A p)).IsBasis2 := eqv_identity_of_indicator _ (fun _ => rfl) (fun _ => by simp [UpperStack, stack,
             basis2])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = ratIndicator ((fun p => x ⟨p, ()⟩) = ω); simp only [stack, basis2, ratIndicator, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem identity_reflect_eqv_identity : (basis2 A).reflect2.IsBasis2 := eqv_identity_of_indicator _ (fun _ => reflect_plane_zero) (fun _ => by
    simp [UpperStack, reflect2, basis2]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem identity_scale_eqv_identity (t : ℝ) : ((basis2 A).scale_transfer_props t).IsBasis2 := eqv_identity_of_indicator _ (fun _ => smul_zero t)
    (fun _ => by simp [UpperStack, scale_transfer_props, basis2])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end Compatibility

theorem pair_mono {s : ℝ} {t t' u u' : Compatibility A} (h : t.Reaches t') (h' : u.Reaches u') : (pair2 s t u).Reaches
    (pair2 s t' u') := (kernel_pair_mono h h' _).up _
theorem matrix_pair_mono {s : ℝ} {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (h : ∀ k, (b k).Reaches (b' k))
    (h' : ∀ i, (a i).Reaches (a' i)) (m : Matrix κ ι ℚ) : (matrixPair s b a m).Reaches (matrixPair s b' a' m) :=
        (kernel_pair_mono (Compatibility.matrix_block_mono2 h) (Compatibility.matrix_block_mono2 h') _).up _
theorem ex_matrix_pair_comap_equiv (e : B ≃ A) (s G : ℝ) (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ) :
    (matrixPair s (fun k => (b k).comap2 e) (fun i => (a i).comap2 e) m).ex F G = (matrixPair s b a m).ex F G
        := by
  unfold matrixPair
  rw [Fintype.card_congr e]
  congr 2
  refine kernel_pair_comap s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem ex_unit_matrix_eq_pair (s G : ℝ) (t u : Compatibility A) :
    (matrixPair s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (pair2 s t u).ex F G := by
  convert WeightedTensor.ex_eq_of_mutual_reachability F G (matrix_pair_single_reaches_pair (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (pair_reaches_matrix_pair_single_one (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem ex_identity_pair_eq_one [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (pair2 s (Compatibility.basis2 A) (Compatibility.basis2 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (WeightedTensor.scaleParameter A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.halfSupportIntegral y = s := by
    rw [halfSupport_congr_range y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), halfSupport_pair]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (WeightedTensor.scaleParameter A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [pair2, WeightedTensor.ex_up, WeightedTensor.ex_eq_of_mutual_reachability F G (b := WeightedTensor.scaleParameter A y), WeightedTensor.ex_eq_exp_of_ne_zero F G h0, WeightedTensor.value_diagonal,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [kernel_pair_upper_stack]; simp [Compatibility.UpperStack, Compatibility.basis2, WeightedTensor.scaleParameter, WeightedTensor.UpperStack]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem ex_matrix_pair_scale (hF : F.PositivelyHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → Compatibility A) (a : ι → Compatibility
    A)
    (m : Matrix κ ι ℚ) : (matrixPair (t * s) (fun k => (b k).scale_transfer_props t) (fun i => (a i).scale_transfer_props t) m).ex F
        (t * G) =
      (matrixPair s b a m).ex F G := by
  rw [← WeightedTensor.ex_scale F hF (matrixPair s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : EuclideanPlane) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (matrixPair s b a m).withGeometry y w c = (matrixPair s b a m).withGeometry y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : EuclideanPlane) + !₂[0, t * s] = t • ((0 : EuclideanPlane) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem reflect_matrix_block (a : ι → Compatibility A) : (Compatibility.matrixBlock a).reflect2 = Compatibility.matrixBlock fun i => (a i).reflect2 := by
  simp only [Compatibility.matrixBlock, Compatibility.reflect2]; congr 1; funext o; cases o <;> simp [Compatibility.reflect_plane_zero]
theorem ex_matrix_pair_reflect_transpose {F F' : Flat} (h : IsVerticalReflection F F') (s G : ℝ) (b : κ → Compatibility A) (a : ι → Compatibility A)
    (m : Matrix κ ι ℚ) : (matrixPair s b a m).ex F' G =
      (matrixPair s (fun i => (a i).reflect2) (fun k => (b k).reflect2) m.transpose).ex F G := by
  unfold matrixPair
  rw [WeightedTensor.ex_up, WeightedTensor.ex_up, WeightedTensor.ex_eq_reflected_ex h, reflect_kernel_pair, reflect_matrix_block, reflect_matrix_block, kernel_pair_ex_swap, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem ex_matrix_pair_le_sum_pairs {s R G : ℝ} (hs : 0 ≤ s) (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).radius2 ≤ R) (ha : ∀ i, (a i).radius2 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (matrixPair s b a m).ex F G ≤ ∑ k, ∑ i, (pair2 s (b k) (a i)).ex F G := matrix_pair_ex_le_sum_pair_ex F b a hs
        m hR (fun k l => (Compatibility.norm_le_radius _ l).trans (hb k))
    (fun i l => (Compatibility.norm_le_radius _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_eigen_rank_ultralimit (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, Compatibility (𝒜 σ)) (t : R → ∀
    σ, Compatibility (𝒜 σ))
    (hu : VanishingRadius (𝒰 : Filter S) u) (ht : VanishingRadius (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (pair2 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : TaggedMatrixRank C R, ConvergesToForm F 𝒰 s u t r ∧ r.IsEigen := by
  refine AsymptoticTools.exists_eigen_of_tagged_limits hs hu ht
    (fun b a m => (exists_ultrafilter_limit 𝒰 fun σ => (AsymptoticTools.scaledGermValuation s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := AsymptoticTools.eventually_abs_ex_le_of_pair_bounds hs hu ht hb b a m
  have h := tendsto_ultrafilterLimit_of_bounded 𝒰 hB
  unfold AsymptoticTools.HasTaggedMatrixLimit
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => WeightedTensor.ex_nonneg F s _))]

theorem ConvergesToForm.one2 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)} {r :
    TaggedMatrixRank C R}
    (h : ConvergesToForm F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (pair2 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one2 ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : Compatibility A), e.up 0 = e := fun e => by cases e; simp [Compatibility.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, ex_unit_matrix_eq_pair] at this
  exact this

theorem ConvergesToForm.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, Compatibility (𝒜 σ)} {t t' : R → ∀
    σ, Compatibility (𝒜 σ)}
    {r : TaggedMatrixRank C R} (h : ConvergesToForm F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : ConvergesToForm F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact WeightedTensor.ex_eq_of_mutual_reachability F s (matrix_pair_mono (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (matrix_pair_mono (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.mapLattice {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem ConvergesToForm.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)} {r :
    TaggedMatrixRank C R}
    (h : ConvergesToForm F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    ConvergesToForm F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.mapLattice f) (Tag.mapLattice g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem ConvergesToForm.reflect2 {F F' : Flat} (hm : IsVerticalReflection F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜
    σ)}
    {t : R → ∀ σ, Compatibility (𝒜 σ)} {r : TaggedMatrixRank C R} (h : ConvergesToForm F 𝒰 s u t r) :
    ConvergesToForm F' 𝒰 s (fun k σ => (t k σ).reflect2) (fun c σ => (u c σ).reflect2) r.reflect2 := by
  intro ι κ _ _ b a m
  rw [OrderedMatrixRank.dual_rank_apply]
  refine (h (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_matrix_pair_reflect_transpose hm]
  simp [Tag.neg2, TaggedRankDuality.dual_up, Compatibility.reflect_reflect2, mul_neg]

end AuxiliaryTheory.PlanarValuation
