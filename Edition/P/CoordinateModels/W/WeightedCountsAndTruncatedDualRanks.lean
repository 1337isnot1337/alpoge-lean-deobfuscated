/- Reading edition
Bounds lattice point counts in weighted simplices and computes ranks of truncated dual
spaces and their annihilators as cardinalities of index sets, using coordinate reversal to
swap index and dual weights.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditionsPart2
import P.CoordinateModels.W.WeightedLatticeCounting

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem factorial_mul_prod_pos (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem finite_weight_le_of_pos (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  pointConfig.finite_weight_le hw T

theorem volume_le_ncard_weight_lt (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := pointConfig.pow_le_ncard_lt hw Finset.univ T hT
  rw [pointConfig.supportedPoints_univ, Finset.card_univ] at h
  rwa [div_le_iff₀ (factorial_mul_prod_pos hw), mul_comm]

theorem extended_state_factor_count_le (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := pointConfig.ncard_le_le_pow hw Finset.univ T hT
  rw [pointConfig.supportedPoints_univ, Finset.card_univ] at h
  rwa [le_div_iff₀ (factorial_mul_prod_pos hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def reverseCoord (v : CoordIndex dep) : CoordIndex dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem reverse_reverse2 (v : CoordIndex dep) : reverseCoord (reverseCoord v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [reverseCoord, Prod.mk.injEq, true_and]; omega)

private theorem weight_map_domain_eq_sum {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem reverse_coord_weight_eq (ω : ι → ℝ) (v : CoordIndex dep) :
    ω (reverseCoord v).1.1 / (p : ℝ) ^ (reverseCoord v).1.2 = ω v.1.1 * coordWeight p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [reverseCoord, coordWeight, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem dual_weight_reverse_eq_index_weight (ω : ι → ℝ) (a : WittMultiIndex dep) :
    dualIndexWeight p ω (a.mapDomain reverseCoord) = indexWeight p ω a := by
  rw [dualIndexWeight, weight_map_domain_eq_sum, indexWeight, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [reverse_coord_weight_eq]

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_weight_pred_eq_dual (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : WittMultiIndex dep | P (indexWeight p ω a) (indexWeight p ω' a)}.ncard =
      {a : WittMultiIndex dep | P (dualIndexWeight p ω a) (dualIndexWeight p ω' a)}.ncard := by
  have hff : ∀ a : WittMultiIndex dep, (a.mapDomain reverseCoord).mapDomain reverseCoord = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show reverseCoord ∘ reverseCoord = id from funext reverse_reverse2, Finsupp.mapDomain_id]
  have e : {a : WittMultiIndex dep | P (indexWeight p ω a) (indexWeight p ω' a)} =
      (·.mapDomain reverseCoord) ⁻¹' {a | P (dualIndexWeight p ω a) (dualIndexWeight p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dual_weight_reverse_eq_index_weight]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem finrank_restrict_support {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem restrict_support_inf {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem finite_index_weight_lt (N : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite :=
  (finite_index_weight_le (p := p) N).subset fun _ (ha : indexWeight p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_inf_add_bounded_annihilator (N : ℝ) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) + Module.finrank K (truncatedAnnihilator p dep K N M) =
      Module.finrank K (truncatedSpace p dep K N) := by
  have hc : M.comap (truncatedSpace p dep K N).subtype = (truncatedSpace p dep K N ⊓ M).comap (truncatedSpace p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [truncatedAnnihilator, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (truncatedSpace p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem finrank_annihilator_eq_ncard_diff {N : ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : Set (WittMultiIndex dep)}
    (h : Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) =
      Module.finrank K ↥(truncatedSpace p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (truncatedAnnihilator p dep K N M) = ({a : WittMultiIndex dep | indexWeight p 1 a < N} \ s).ncard := by
  have h1 := finrank_inf_add_bounded_annihilator (p := p) N M
  have h2 : Module.finrank K ↥(truncatedSpace p dep K N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard :=
    finrank_restrict_support _
  have h3 : Module.finrank K ↥(truncatedSpace p dep K N ⊓ restrictSupport K s) =
      ({a : WittMultiIndex dep | indexWeight p 1 a < N} ∩ s).ncard := by
    rw [truncatedSpace, weightBelow, restrict_support_inf, finrank_restrict_support]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : WittMultiIndex dep | indexWeight p 1 a < N} s
    (finite_index_weight_lt N)
  omega

private theorem finrank_inf_comap_of_inverse {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_inf_comap_translate (N : ℝ) (y : CoordinateFamily p ι K) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M.comap (translateWitt dep K y).toLinearMap) =
      Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) := by
  have h1 : ∀ z : CoordinateFamily p ι K, ∀ Q, translateWitt dep K z (translateWitt dep K (-z) Q) = Q := fun z Q => by
    rw [← translate_witt_add, add_neg_cancel, translate_witt_zero, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrank_inf_comap_of_inverse (g := (translateWitt dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => translate_mem_weight_lt hnn y) (fun _ => translate_mem_weight_lt hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrank_weight_lt (N : ℝ) :
    Module.finrank K (weightBelow p dep K 1 N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard :=
  finrank_restrict_support _

theorem finrank_eq_ncard_weight_lt (N : ℝ) :
    Module.finrank K (TruncatedDual p dep K N) = {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.ncard := by
  rw [show Module.finrank K (TruncatedDual p dep K N) = Module.finrank K (truncatedSpace p dep K N) from
    Subspace.dual_finrank_eq, truncatedSpace, finrank_weight_lt]
  exact ncard_weight_pred_eq_dual 1 1 fun x _ => x < N

theorem finrank_annihilator_vanishing (N : ℝ) (y : CoordinateFamily p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (translatedWeightAbove dep K y ω θ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ dualIndexWeight p ω a ≤ θ}.ncard := by
  rw [finrank_annihilator_eq_ncard_diff (M := translatedWeightAbove dep K y ω θ) (s := {a | θ < indexWeight p ω a})
    (finrank_inf_comap_translate N y (weightAbove p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_weight_pred_eq_dual 1 ω fun x z => x < N ∧ z ≤ θ)

theorem finrank_annihilator_weight_lt (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ γ ≤ dualIndexWeight p τ a}.ncard := by
  rw [finrank_annihilator_eq_ncard_diff (M := weightBelow p dep K τ γ) (s := {a | indexWeight p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_weight_pred_eq_dual 1 τ fun x z => x < N ∧ γ ≤ z)

theorem scaled_dual_finrank_le_weight_lt {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (CoordIndex dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (CoordIndex dep) * Module.finrank K (TruncatedDual p dep K N) ≤
      Module.finrank K (weightBelow p dep K 1 (θ * N)) := by
  set w : CoordIndex dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using coord_weight_pos (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using coord_weight_le_one (p := p) v
  have hA : (Module.finrank K (TruncatedDual p dep K N) : ℝ) ≤
      {a : WittMultiIndex dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (TruncatedDual p dep K N) = Module.finrank K (truncatedSpace p dep K N) from
      Subspace.dual_finrank_eq, truncatedSpace, finrank_weight_lt]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : indexWeight p 1 a < N) => ha.le)
      (finite_weight_le_of_pos hw N)
  rw [finrank_weight_lt]
  set b := Fintype.card (CoordIndex dep)
  have hc := (factorial_mul_prod_pos hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (extended_state_factor_count_le hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := volume_le_ncard_weight_lt hw (mul_pos hθ hN)

end AuxiliaryTheory.CoordinateModels.WittPolynomials
