/- Reading edition
Builds germs of sequences approaching a base point at rate 1/n with rescaled valuations,
and proves the tangent cone satisfies scaling, distance and comparison identities in the
ultralimit.
-/

module

public import P.Auxiliary.F.FlatStripDistanceComparisonPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace PlaneGeometry2
variable {P : Type} (G : GeodesicValuation P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def clampUnit (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clampUnit_mem (r : ℝ) : clampUnit r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem clampUnit_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clampUnit r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem germ_geodesic_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.interp (p.1 n) (q.1 n) (clampUnit r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := clampUnit_mem r
  refine ⟨b + b', fun n => ?_⟩
  have h := d_le_of_segment_distances G.toTensorValuation hc (G.interp_spec (p.1 n) (q.1 n) _ hc).1
    (G.interp_spec _ _ _ hc).2 z
  rw [G.d_comm (p.1 n), G.d_comm (q.1 n), G.d_comm] at h
  have h0 := hb 0
  have hAtZero := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 hAtZero
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def germGeodesic (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.interp (p.1 n) (q.1 n) (clampUnit r), germ_geodesic_bounded G z p q r⟩

theorem germ_ray_bounded (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.interp z p (clampUnit (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [d_left_geodesic G _ _ (clampUnit_mem _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.d_nonneg _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * clampUnit (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [clampUnit, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def upperRay (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.interp z p (clampUnit (t / n)), germ_ray_bounded G z p t⟩

def scaledGermValuation (n : ℕ) : TensorValuation (Germ G z) :=
  (G.comap2 fun p : Germ G z => p.1 n).scale_transfer_props n (Nat.cast_nonneg n)

theorem scaledGermValuation_d (n : ℕ) (p q : Germ G z) : (scaledGermValuation G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [scaledGermValuation]

theorem eventually_ratio_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def TangentRealization {Q : Type} (G₁ : TensorValuation Q) (upperRay : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.interp z p (s / n)) (G.interp z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (upperRay p s) (upperRay p' t)))

theorem exists_tangent_cone : ∃ (Q : Type) (G₁ : GeodesicValuation Q) (upperRay : P → ℝ → Q), (∀ O, G.AsympMonotone O → G₁.AsympMonotone O) ∧
    (∀ x : LabeledTensor P, G₁.val { x with y := fun v => upperRay (x.y v) 1 } ≤ G.val x) ∧
      TangentRealization G z G₁.toTensorValuation upperRay := by
  obtain ⟨F, hF, hFSpec⟩ := TensorValuation.exists_ultralimit (hyperfilter ℕ) (scaledGermValuation G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.d_triangle (p.1 n) z (q.1 n)
    rw [G.d_comm (p.1 n) z] at h
    rw [scaledGermValuation_d]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := TensorValuation.tendsto_d hF
  refine ⟨Germ G z, ⟨F, germGeodesic G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, upperRay G z,
    fun O hO => hFSpec O (.of_forall fun n => TensorValuation.AsympMonotone.scale_transfer_props (hO.comap2 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [scaledGermValuation_d, germGeodesic, clampUnit_of_mem hr, (G.interp_spec _ _ r hr).1]; ring
  · simp only [scaledGermValuation_d, germGeodesic, clampUnit_of_mem hr, (G.interp_spec _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_ratio_mem_Icc zero_le_one] with n ⟨hn, h1⟩
    have := G.isBetweenAt_of_affine x.T (fun _ => z) x.y (fun v => G.interp z (x.y v) (1 / n)) h1
      fun v => G.interp_spec _ _ _ h1
    rw [G.preservesRelation2 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (mkLabeled x.T fun v => G.interp z (x.y v) (clampUnit (1 / n))) ≤ _
    rw [clampUnit_of_mem h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [eventually_ratio_mem_Icc hs, eventually_ratio_mem_Icc ht] with n hs' ht'
    rw [scaledGermValuation_d]
    show (n : ℝ) * G.d (G.interp z p (clampUnit (s / n))) (G.interp z p' (clampUnit (t / n))) = _
    rw [clampUnit_of_mem hs'.2, clampUnit_of_mem ht'.2]

namespace TangentRealization
variable {G z} {Q : Type} {G₁ : TensorValuation Q} {upperRay : P → ℝ → Q} (h : TangentRealization G z G₁ upperRay)
include h

theorem dist_ray_same (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (upperRay p s) (upperRay p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ratio_mem_Icc hs, eventually_ratio_mem_Icc ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [d_geodesic_geodesic G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem dist_ray_zero (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (upperRay p 0) (upperRay p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ratio_mem_Icc ht] with n ⟨hn, ht'⟩
    rw [zero_div, d_eq_of_d_eq_zero_left _ (d_geodesic_zero_left G z p), d_left_geodesic G _ _ ht']
    field_simp))

theorem dist_ray_one_le (p p' : P) : G₁.d (upperRay p 1) (upperRay p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [eventually_ratio_mem_Icc zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (d_geodesic_same_left_le G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem dist_ray_of_geodesic_triple {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (upperRay a s) (upperRay b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ratio_mem_Icc hs, eventually_ratio_mem_Icc ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.d_triangle (G.interp z a (s / n)) z (G.interp z b (t / n))
    have h2 := G.d_triangle a (G.interp z a (s / n)) b
    have h3 := G.d_triangle (G.interp z a (s / n)) (G.interp z b (t / n)) b
    rw [G.d_comm _ z, d_left_geodesic G _ _ hs', d_left_geodesic G _ _ ht'] at h1
    rw [hab, G.d_comm a, d_geodesic_right G _ _ hs'] at h2
    rw [d_geodesic_right G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem dist_ray_sq_le (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.interp z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (upperRay q s) (upperRay p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_ratio_mem_Icc hs, eventually_ratio_mem_Icc ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := d_geodesic_sq_le G z q hs' (G.interp z p (t / n))
  rw [d_left_geodesic G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.interp z q (s / n)) (G.interp z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end TangentRealization

end PlaneGeometry2

end AuxiliaryTheory
