/- Reading edition
Shows zero loci of forms contain the empty set, are closed under union and normal-subgroup
translates, and that closedness for a larger group means closedness for a finite-index
subgroup plus saturation.
-/

import P.SpecialSubvarieties.S.SlashOperatorGrowthBounds
import P.SpecialSubvarieties.T.TopLevelAssemblyLemmas
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer
set_option autoImplicit false
namespace Siegel4.FiniteIndexZilberPink
open Matrix Complex Set Siegel4.Uniformity2 Siegel4.uniformThetaSelfBound Siegel4.GaloisEquivThetaRatios
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie domain2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {Λ Γ : Subgroup G}
  {f f' : CoordinateFamily g → ℂ} {W : Set (CoordinateFamily g)}

theorem exists_nonvanishing_on_finite {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', b1, b2⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, first_index_card_le_two_pow_T, hF⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f first_index_card_le_two_pow_T f' b1 c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => b2 (v ▸ z)) fun v => hF x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem isForm_const (c : ℂ) : IsForm2 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem isForm_mul2 (h : IsForm2 𝔥 a j w Λ k f) (h' : IsForm2 𝔥 a j w Λ l f') : IsForm2 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.tagCoordMap
  obtain ⟨C', n', b'⟩ := h'.tagCoordMap
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := det_im_pos t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem isForm_add2 (h : IsForm2 𝔥 a j w Λ k f) (h' : IsForm2 𝔥 a j w Λ k f') : IsForm2 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.tagCoordMap
  obtain ⟨C', n', b'⟩ := h'.tagCoordMap
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (det_im_pos t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (trace_transpose_mul_self_nonneg Y)
  have b1 := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have b2 := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have first_index_card_le_two_pow_T : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right first_index_card_le_two_pow_T p]
theorem empty_closed : Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) ∅ :=
  closed_iff_separating.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, isForm_const 1⟩, one_ne_zero, nofun⟩⟩
theorem union_closed (Y Z : Set (CoordinateFamily g)) (y : Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) Y) (z : Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) Z) :
    Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) (Y ∪ Z) :=
  closed_iff_separating.2 ⟨union_subset (closed_iff_separating.1 y).1 (closed_iff_separating.1 z).1, fun x u n =>
    let ⟨_, ⟨_, b1⟩, b2, first_index_card_le_two_pow_T⟩ := (closed_iff_separating.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, hVanish43⟩ := (closed_iff_separating.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, isForm_mul2 b1 c1⟩, mul_ne_zero b2 c2, fun σ v => mul_eq_zero.2 (v.imp (first_index_card_le_two_pow_T σ) (hVanish43 σ))⟩⟩

variable (d : ActionCompatibilityData 𝔥 a j w)
include d
theorem mapsTo_of_closed (h : Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨a_mem_Icc d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem slash_isForm (n : Λ.Normal) (h : IsForm2 𝔥 a j w Λ k f) (γ : G) : IsForm2 𝔥 a j w Λ k (certificateBoxes a j k f γ) :=
  have b := slash_growthBound d ⟨h.holo, h.tagCoordMap⟩ γ
  ⟨b.1, fun δ u τ t => by rw [certificate_action d γ δ t, slash_eq_of_mul_inv_mem d h (n.conj_mem δ u γ) t], b.2⟩
theorem closed_image (n : Λ.Normal) (h : Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) W) (γ : G) :
    Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := closed_iff_separating.1 h
  refine closed_iff_separating.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ a_mem_Icc d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, hFinite35⟩ := h2 _ (a_mem_Icc d γ⁻¹ u) fun v => z ⟨_, v, act_act_inv2 d γ u⟩
  refine ⟨_, ⟨k, slash_isForm d n f1 γ⁻¹⟩, mt (slash_eq_zero_iff d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [slash_eq_zero_iff d _ (a_mem_Icc d γ (h1 v)), act_inv_act2 d γ (h1 v)]
  exact hFinite35 y v
theorem closed_iff_closed_and_saturated (n : Λ.Normal) (bounds_pull : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (CoordinateFamily g)) :
    Closed2 (domain2 𝔥) (forms2 𝔥 a j w Γ) W ↔ Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) W ∧ hom_isSaturated a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.tagCoordMap⟩, t.2⟩,
    (saturate_eq_self_iff d (closed_iff_separating.1 h).1).2 (mapsTo_of_closed d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := closed_iff_separating.1 h
  refine closed_iff_separating.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, hFinite35⟩ := h2 p u z
  obtain ⟨F, ⟨b1, b2⟩, first_index_card_le_two_pow_T⟩ := exists_nonvanishing_on_finite (𝒱 := {f | IsForm2 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, hFinite35⟩
    (fun f u f' v c => ⟨isForm_add2 u.1 (zero_add k ▸ isForm_mul2 (isForm_const c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨slash_isForm d n f1 c.out, fun x t => (slash_eq_zero_iff d _ (h1 t)).2 (hFinite35 _ ((saturate_eq_self_iff d h1).1 e _ hc x t))⟩,
        fun v => f2 (act_act_inv2 d c.out u ▸ (slash_eq_zero_iff d _ (a_mem_Icc d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (norm2 g 𝔥 G a j w d Λ F ⟨k, b1⟩).2 bounds_pull Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ b2 x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine first_index_card_le_two_pow_T _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, act_mul4 d _ _ u, b1.inv _ (inv_mem s.2) _ (a_mem_Icc d γ u), v2, mul_zero]
theorem domain_isAction (Γ : Subgroup G) : isActionOn a Γ (domain2 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨a_mem_Icc d γ u, fun δ _ => act_mul4 d δ γ u⟩⟩
theorem periodRepresentation_of_normal (n : Λ.Normal) (bounds_pull : Λ.FiniteIndex) : PeriodRepresentation a Λ (domain2 𝔥) (forms2 𝔥 a j w Λ) (forms2 𝔥 a j w ⊤) :=
  ⟨domain_isAction d ⊤, bounds_pull, empty_closed, union_closed, fun _ h => closed_image d n h, fun _ h => mapsTo_of_closed d h, closed_iff_closed_and_saturated d n bounds_pull le_top⟩
theorem saturate_saturate_of_le (le : Λ ≤ Γ) (h : W ⊆ domain2 𝔥) : hom_isSaturated a Γ (hom_isSaturated a Λ W) = hom_isSaturated a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [act_mul4 d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem heightLeftTail_iff_exists (le : Λ ≤ Γ) (S' : Set (CoordinateFamily g)) : IsSpecialSet 𝔥 a Γ S' ↔ ∃ S, IsSpecialSet 𝔥 a Λ S ∧ S' = hom_isSaturated a Γ S :=
  ⟨fun ⟨𝔨, k1_2, k2, e⟩ => ⟨_, ⟨𝔨, k1_2, k2, rfl⟩, e.trans (saturate_saturate_of_le d le (Top.domain_mono2 k1_2)).symm⟩,
    fun ⟨_, ⟨𝔨, k1_2, k2, e⟩, e'⟩ => ⟨𝔨, k1_2, k2, by rw [e', e, saturate_saturate_of_le d le (Top.domain_mono2 k1_2)]⟩⟩
theorem weaklySpecial_image (dom : embeddingDomainCorrespondence) (n : Λ.Normal) (h : IsSpecialSet 𝔥 a Λ W) (γ : G) : IsSpecialSet 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, k1_2, k2, rfl⟩ := h
  obtain ⟨hDom, b1, b2⟩ := dom g 𝔥 G a j w d γ 𝔨 k1_2
  have m := Top.domain_mono2 k1_2
  refine ⟨hDom, b1, b2 ▸ k2.image _, b2 ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← act_mul4 d _ _ (m u), ← act_mul4 d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← act_mul4 d _ _ (m u), ← act_mul4 d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end Siegel4.FiniteIndexZilberPink
