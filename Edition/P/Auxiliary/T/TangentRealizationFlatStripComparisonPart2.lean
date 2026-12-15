/- Reading edition
In geodesic spaces with tangent realizations obtained from rescaled distances, proves
joined rays form a geodesic line and embeds a planar half-strip isometrically, yielding a
flat positively homogeneous asymptotic comparison.
-/

module

public import P.Auxiliary.P.PlaneComparisonPointsForGeodesicsPart2
public import P.Auxiliary.T.TangentGermRealizationPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace PlaneGeometry2
variable {P : Type} {G : GeodesicValuation P}

theorem tendsto_scaled_deriv_hyperfilter {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem dist_geodesic_toward_right (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp (G.interp a b r) b τ) = G.d q (G.interp a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine d_eq_of_d_eq_zero_right _ (d_geodesic_eq_zero_of_le G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.d_triangle a (G.interp a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [d_left_geodesic G a b hr, d_left_geodesic G _ b hτ, d_geodesic_right G a b hr]; ring
  · rw [d_geodesic_right G _ b hτ, d_geodesic_right G a b hr]; ring

theorem dist_geodesic_toward_left (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp (G.interp a b r) a τ) = G.d q (G.interp a b (r - τ * r)) := by
  have hza : G.d (G.interp a b r) a = r * G.d a b := by rw [G.d_comm, d_left_geodesic G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine d_eq_of_d_eq_zero_right _ (d_geodesic_eq_zero_of_le G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.d_triangle _ (G.interp a b r) b).trans_eq ?_)) q
  · rw [G.d_comm, d_geodesic_right G _ a hτ, hza]; ring
  · rw [G.d_comm _ (G.interp a b r), d_left_geodesic G _ a hτ, hza, d_geodesic_right G a b hr]; ring

noncomputable def joinedRays {Q : Type} (upperRay : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then upperRay b (t / β) else upperRay a (-t / α)

namespace TangentRealization
variable {Q : Type} {G₁ : TensorValuation Q} {upperRay : P → ℝ → Q}

theorem dist_joinedRays {z a b : P} (h : TangentRealization G z G₁ upperRay) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (joinedRays upperRay a b (G.d z a) (G.d z b) s) (joinedRays upperRay a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (upperRay b (u / G.d z b)) (upperRay a (-v / G.d z a)) = |u - v| := fun u v hu hv => by
    rw [G₁.d_comm, h.dist_ray_of_geodesic_triple hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold joinedRays
  split_ifs with hs ht ht
  · rw [h.dist_ray_same _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.d_comm, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.dist_ray_same _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem dist_sq_joinedRays_le {a b q : P} {r κ : ℝ} (h : TangentRealization G (G.interp a b r) G₁ upperRay)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (upperRay q s) (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.interp a b r)) * κ * t + (s * G.d q (G.interp a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendsto_scaled_deriv_hyperfilter hd (t / G.d a b)
  have hDistSymm : G.d (G.interp a b r) q = G.d q (G.interp a b r) := G.d_comm ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold joinedRays
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.dist_ray_sq_le b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ratio_mem_Icc (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [dist_geodesic_toward_right a b q hr' hm, hDistSymm]
      congr 4; field_simp
    · rw [d_geodesic_right G a b hr', div_mul_cancel₀ _ hβ.ne', hDistSymm]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.dist_ray_sq_le a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ratio_mem_Icc ht'] with n ⟨hn, hm⟩
      rw [dist_geodesic_toward_left a b q hr' hm, hDistSymm]
      congr 4; field_simp; ring
    · rw [G.d_comm _ a, d_left_geodesic G a b hr', div_mul_cancel₀ _ hα.ne', hDistSymm]; field_simp; ring

theorem joinedRays_cosine_comparison {a b q : P} {r θ : ℝ} (h : TangentRealization G (G.interp a b r) G₁ upperRay)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    isComparisonPoint G₁ (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b)) (upperRay q s)
      (s • G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.interp a b r)) * Real.cos θ * t + (s * G.d q (G.interp a b r)) ^ 2 :=
    fun t => by
      rw [dist_sq_plane_coords]; simp
      linear_combination (s * G.d q (G.interp a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine isComparisonPoint_of_le_of_eq G₁ hγ (fun t => (h.dist_sq_joinedRays_le hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.d_nonneg ..) dist_nonneg two_ne_zero, hX, joinedRays, if_pos le_rfl, zero_div,
    G₁.d_comm, h.dist_ray_zero _ _ hs, G.d_comm]
  ring

end TangentRealization

theorem exists_isometric_strip {Q₁ : Type} {G₁ : GeodesicValuation Q₁} {upperRay : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : TangentRealization G (G.interp a b r) G₁.toTensorValuation upperRay) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) (hQSecondPos : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : EuclideanPlane → Q₁, (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (upperRay (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.interp a b r) a = r * G.d a b := by rw [G.d_comm, d_left_geodesic G a b hr']
  have hzb := d_geodesic_right G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.dist_joinedRays (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have hTPos : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := exists_isometric_half_strip G₁ hγ (q := upperRay q T) (Q := T • Q) (mul_pos hTPos hQSecondPos)
    (by rw [hQ]; exact h.joinedRays_cosine_comparison hr hd hab hγ hTPos.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.interp (joinedRays upperRay a b _ _ s) (upperRay q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have hInvTLtOne : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (upperRay a 1) = 0
    rw [hA, e0, joinedRays, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact d_geodesic_zero_left G₁ _ _
  · show G₁.d (f B) (upperRay b 1) = 0
    rw [hB, e0, joinedRays, if_pos hβ.le, div_self hβ.ne']
    exact d_geodesic_zero_left G₁ _ _
  · have e := hf' 0 T⁻¹ hInvTLtOne
    rw [smul_smul, inv_mul_cancel₀ hTPos.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : EuclideanPlane) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (upperRay q 1) = 0
    rw [e, joinedRays, if_pos le_rfl, zero_div, G₁.d_comm]
    refine d_geodesic_eq_zero_of_le G₁ ⟨(inv_pos.2 hTPos).le, hInvTLtOne.le⟩ ?_ ?_
    · rw [h.dist_ray_zero _ _ zero_le_one, h.dist_ray_zero _ _ hTPos.le, one_mul, inv_mul_cancel_left₀ hTPos.ne']
    · rw [h.dist_ray_same _ zero_le_one hTPos.le, h.dist_ray_zero _ _ hTPos.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convex_horizontal_strip (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : EuclideanPlane => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem horizontal_strip_mem_nhds {h : ℝ} {c : EuclideanPlane} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : EuclideanPlane →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

theorem exists_flat_of_geodesic_deriv (G : GeodesicValuation P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.interp a b r))
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F'.AsympMonotone O) ∧
      ∀ (x : LabeledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.supportLogLe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, upperRay, hCover, hQ1Spec, hcone⟩ := exists_tangent_cone G (G.interp a b r)
  have hQSecondPos : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, hfProp⟩ := exists_isometric_strip hcone hr hab hd hA hB hQ hQSecondPos
    (lt_add_of_pos_right 1 (div_pos hc hQSecondPos))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, hQSecondPos.le] <;> linarith
  obtain ⟨F', hhom, hSpec, hle⟩ := G₁.exists_homogeneous_flat_of_isometry f _ (convex_horizontal_strip _) c
    (horizontal_strip_mem_nhds hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => hSpec O (hCover O hO), fun x N ε l hN hε hl hx => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (convex_horizontal_strip _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => upperRay (x.y v) 1 } + ε * N :=
      G₁.val_le_of_close (x := { x with y := fun v => upperRay (x.y v) 1 }) hN _ hε fun v => by
        refine d_le_of_sq_le_sq _ hε ((dist_sq_barycenter_le _ f _ (convex_horizontal_strip _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (hx v)))
        rw [d_eq_of_d_eq_zero_right _ (hfProp i)]
        exact pow_le_pow_left₀ (G₁.d_nonneg ..) (hcone.dist_ray_one_le _ _) 2
    _ ≤ G.val x + ε * N := by linarith [hQ1Spec x]

end PlaneGeometry2

end AuxiliaryTheory
