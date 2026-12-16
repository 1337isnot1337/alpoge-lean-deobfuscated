/- Reading edition
For convex H ∈ 𝓝 c where ι is isometric into G, the monotone s → 0+ limit of
rescaledValuation G ι c s yields a positively homogeneous Flat F preserving AsympMonotone
with F.val x ≤ (translatedValuation G ι c).val x whenever ∀ v, c + x.y v ∈ H.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFramework
public import P.Auxiliary.T.TensorRestrictionAndMixtureExtension

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.TangentValuation

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

noncomputable def translatedValuation : TensorValuation EuclideanPlane := G.comap2 fun p => ι (c + p)

noncomputable def rescaledValuation (s : ℝ) : TensorValuation EuclideanPlane :=
  ((translatedValuation G ι c).comap2 fun p => s • p).scale |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem rescaled_val_of_pos {s : ℝ} (hs : 0 < s) (x : LabeledTensor EuclideanPlane) :
    (rescaledValuation G ι c s).val x = s⁻¹ * (translatedValuation G ι c).val (mkLabeled x.T fun v => s • x.y v) := by
  rw [rescaledValuation, TensorValuation.scale_val, abs_of_pos hs]
  rfl

theorem asymp_monotone_rescaled {O : GrowthClass} (h : G.AsympMonotone O) (s : ℝ) : (rescaledValuation G ι c s).AsympMonotone O :=
  TensorValuation.AsympMonotone.scale (TensorValuation.AsympMonotone.comap2 (TensorValuation.AsympMonotone.comap2 h _) _) _ _

theorem rescaled_val_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : LabeledTensor EuclideanPlane) :
    (rescaledValuation G ι c s).val (mkLabeled x.T fun v => t • x.y v) = t * (rescaledValuation G ι c (s * t)).val x := by
  rw [rescaled_val_of_pos G ι c hs, rescaled_val_of_pos G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set EuclideanPlane}

theorem eventually_translate_smul_mem (hc : H ∈ 𝓝 c) (p : EuclideanPlane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem translated_val_smul_le (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabeledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (translatedValuation G ι c).val (mkLabeled x.T fun v => r • x.y v) ≤ r * (translatedValuation G ι c).val x := by
  have h := G.val_le_convex_of_segment x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.constLabel_zero x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem rescaled_val_le_translated (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabeledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (rescaledValuation G ι c r).val x ≤ (translatedValuation G ι c).val x := by
  rw [rescaled_val_of_pos G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact translated_val_smul_le G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem exists_rescaled_val_limit (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabeledTensor EuclideanPlane) : ∃ a, Tendsto (fun s => (rescaledValuation G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => eventually_translate_smul_mem hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact TensorValuation.nonneg2 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι (mkLabeled x.T fun v => t • x.y v) (hmem ht) hr
  rw [rescaled_val_smul G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (rescaledValuation G ι c s).val x ≤ (rescaledValuation G ι c t).val x
  rwa [rescaled_val_of_pos G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem eventually_rescaled_dist_eq (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : EuclideanPlane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (rescaledValuation G ι c s).d p q = dist p q := by
  filter_upwards [eventually_translate_smul_mem hc p, eventually_translate_smul_mem hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [rescaledValuation, translatedValuation, TensorValuation.scale_d, TensorValuation.comap_d, TensorValuation.comap_d, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem homogeneous_of_rescaled_limit (F : Flat) (h : ∀ x, Tendsto (fun s => (rescaledValuation G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.PositivelyHomogeneous := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.constLabel_zero x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rescaled_val_smul G ι c hs ht x).symm

theorem exists_homogeneous_flat_le (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F.AsympMonotone O) ∧
      ∀ x : LabeledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (translatedValuation G ι c).val x := by
  choose f hf using exists_rescaled_val_limit G hH hc hι
  obtain ⟨F, rfl, hFLimit⟩ := TensorValuation.exists_limit_of_tendsto (rescaledValuation G ι c) f hf
  have hDistEq : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensorValuation.tendsto_d hf p q)
      (tendsto_const_nhds.congr' ((eventually_rescaled_dist_eq G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, hDistEq⟩, homogeneous_of_rescaled_limit G _ hf, fun O hO => hFLimit O (.of_forall (asymp_monotone_rescaled G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι x hx hs

end AuxiliaryTheory.TangentValuation
