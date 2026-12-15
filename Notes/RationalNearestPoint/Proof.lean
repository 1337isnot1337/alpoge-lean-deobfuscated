import Mathlib

open Matrix

namespace RationalNearestPoint

-- No completeness is used. K can be ℚ or any other ordered field.
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- The point with weights `c`. It is linear in `c`. -/
abbrev mix (w : σ → ι → K) : (σ → K) →ₗ[K] ι → K := Fintype.linearCombination K w

/-- Weights on the labels in `S` with total one. Negative weights are allowed. -/
structure Affine (S : Finset σ) (c : σ → K) : Prop where
  total : ∑ s, c s = 1
  support : ∀ s ∉ S, c s = 0

/-- Nonnegative weights on `S` with total one. -/
structure Convex (S : Finset σ) (c : σ → K) : Prop extends Affine S c where
  nonneg : ∀ s, 0 ≤ c s

theorem square_nonneg (v : ι → K) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [Fintype ι] in
theorem vertex [DecidableEq σ] {S : Finset σ} {s : σ} (hs : s ∈ S) :
    Convex S (Pi.single s (1 : K)) where
  total := by simp
  support t ht := Pi.single_eq_of_ne (by rintro rfl; exact ht hs) _
  nonneg t := by rw [Pi.single_apply]; split_ifs <;> simp

-- Project 01 · P.M77473 · lines 8–13 · adapted
theorem projection (V : Submodule K (ι → K)) (x : ι → K) : ∃ v ∈ V, ∀ u ∈ V, u ⬝ᵥ (x - v) = 0 := by
  have split : IsCompl V (LinearMap.BilinForm.orthogonal (dotProductBilin K K) V) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h =>
      (dotProduct_comm y x).trans h).2
        (Submodule.disjoint_def.2 fun x a b => dotProduct_self_eq_zero.1 (b x a))
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 (split.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  exact ⟨v, hv, fun u hu => by rw [add_sub_cancel_left]; exact hz u hu⟩

variable (w : σ → ι → K)

/-- Forget the inequalities. Linear algebra gives the nearest point of the affine span. -/
theorem foot {S : Finset σ} (hS : S.Nonempty) :
    ∃ a, Affine S a ∧ ∀ d, Affine S d → (mix w d - mix w a) ⬝ᵥ mix w a = 0 := by
  classical
  let A : Submodule K (σ → K) :=
    { carrier := {b | ∑ s, b s = 0 ∧ ∀ s ∉ S, b s = 0}
      zero_mem' := ⟨by simp, fun _ _ => rfl⟩
      add_mem' := fun a b => ⟨by simp [Finset.sum_add_distrib, a.1, b.1],
        fun s h => by simp [a.2 s h, b.2 s h]⟩
      smul_mem' := fun r _ a => ⟨by simp [← Finset.mul_sum, a.1], fun s h => by simp [a.2 s h]⟩ }
  obtain ⟨s, hs⟩ := hS
  have e := vertex (K := K) hs
  obtain ⟨_, ⟨b, hb, rfl⟩, orth⟩ := projection (A.map (mix w)) (mix w (Pi.single s 1))
  have ha : Affine S (Pi.single s 1 - b) :=
    ⟨by simp only [Pi.sub_apply, Finset.sum_sub_distrib, e.total, hb.1, sub_zero],
      fun t ht => by rw [Pi.sub_apply, e.support t ht, hb.2 t ht, sub_zero]⟩
  refine ⟨_, ha, fun d hd => ?_⟩
  rw [← map_sub, map_sub (mix w) (Pi.single s 1) b]
  exact orth _ ⟨_, ⟨by
      have := ha.total
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hd.total] at this ⊢
      linarith,
    fun t ht => by rw [Pi.sub_apply, hd.support t ht, ha.support t ht, sub_zero]⟩, rfl⟩

omit [Fintype σ] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Along the segment from `x` to the foot `p`, only the distance to `p` changes. -/
theorem toward {x p : ι → K} (orth : (x - p) ⬝ᵥ p = 0) (t : K) :
    (x + t • (p - x)) ⬝ᵥ (x + t • (p - x)) =
      p ⬝ᵥ p + (1 - t) ^ 2 * ((x - p) ⬝ᵥ (x - p)) := by
  have eq : x + t • (p - x) = p + (1 - t) • (x - p) := by module
  rw [eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, orth,
    dotProduct_comm p (x - p)]
  ring

-- Project 01 · P.M77473 · lines 20–66 · adapted
/-- If the foot has a negative weight, walk toward it until the first weight reaches zero. -/
theorem reach_facet [DecidableEq σ] {S : Finset σ} {a d : σ → K} (ha : Affine S a)
    (orth : (mix w d - mix w a) ⬝ᵥ mix w a = 0) (hd : Convex S d) {r : σ} (hr : a r < 0) :
    ∃ m ∈ S, ∃ d', Convex (S.erase m) d' ∧ mix w d' ⬝ᵥ mix w d' ≤ mix w d ⬝ᵥ mix w d := by
  classical
  obtain ⟨m, hm, first⟩ := (Finset.univ.filter fun s => a s < 0).exists_min_image
    (fun s => d s / (d s - a s)) ⟨r, by simpa using hr⟩
  have am : a m < 0 := by simpa using hm
  have gap {s : σ} (hs : a s < 0) : 0 < d s - a s := by linarith [hd.nonneg s]
  set t := d m / (d m - a m) with ht
  have t0 : 0 ≤ t := div_nonneg (hd.nonneg m) (gap am).le
  have t1 : t ≤ 1 := (div_le_one (gap am)).2 (by linarith)
  refine ⟨m, not_not.1 fun h => am.ne (ha.support m h), d + t • (a - d), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hd.total, ha.total]
    ring
  · intro s hs
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases same : s = m
    · subst same
      have := (gap am).ne'
      rw [ht]
      field_simp
      ring
    · have out : s ∉ S := fun h => hs (Finset.mem_erase.2 ⟨same, h⟩)
      rw [hd.support s out, ha.support s out]
      ring
  · intro s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases lt_or_ge (a s) 0 with neg | nonneg
    · have := (le_div_iff₀ (gap neg)).1 (first s (by simpa using neg))
      linarith
    · nlinarith [mul_nonneg t0 nonneg, mul_nonneg (sub_nonneg.2 t1) (hd.nonneg s)]
  · rw [map_add, map_smul, map_sub, toward orth t]
    have start := toward orth 0
    simp only [zero_smul, add_zero, sub_zero, one_pow, one_mul] at start
    rw [start]
    have shrink : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.2 t1) (by linarith)
    linarith [mul_le_of_le_one_left (square_nonneg (mix w d - mix w a)) shrink]

-- Project 01 · P.M77473 · lines 68–82 · adapted
/-- Induction on the set of labels. Either the foot is in the hull, or the best of the
finitely many facets wins. -/
theorem exists_shortest (S : Finset σ) (hS : S.Nonempty) :
    ∃ c, Convex S c ∧ ∀ d, Convex S d → mix w c ⬝ᵥ mix w c ≤ mix w d ⬝ᵥ mix w d := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    obtain ⟨a, ha, orth⟩ := foot w hS
    by_cases inside : ∀ s, 0 ≤ a s
    · refine ⟨a, ⟨ha, inside⟩, fun d hd => ?_⟩
      have := toward (orth d hd.toAffine) 0
      simp only [zero_smul, add_zero, sub_zero, one_pow, one_mul] at this
      linarith [square_nonneg (mix w d - mix w a)]
    push Not at inside
    obtain ⟨r, hr⟩ := inside
    have nonempty {m : σ} {d : σ → K} (hd : Convex (S.erase m) d) : (S.erase m).Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty] at empty
      have := hd.total
      rw [Finset.sum_eq_zero fun s _ => hd.support s (by simp [empty])] at this
      exact zero_ne_one this
    choose! best hbest using fun (m : σ) (h : m ∈ S ∧ (S.erase m).Nonempty) =>
      ih _ (Finset.erase_ssubset h.1) h.2
    let facets := S.filter fun m => (S.erase m).Nonempty
    have descend {d : σ → K} (hd : Convex S d) :
        ∃ m ∈ facets, mix w (best m) ⬝ᵥ mix w (best m) ≤ mix w d ⬝ᵥ mix w d := by
      obtain ⟨m, hm, d', hd', le⟩ := reach_facet w ha (orth d hd.toAffine) hd hr
      exact ⟨m, Finset.mem_filter.2 ⟨hm, nonempty hd'⟩,
        ((hbest m ⟨hm, nonempty hd'⟩).2 d' hd').trans le⟩
    obtain ⟨s, hs⟩ := hS
    obtain ⟨m₀, h₀, -⟩ := descend (vertex hs)
    obtain ⟨m, hm, least⟩ := facets.exists_min_image
      (fun m => mix w (best m) ⬝ᵥ mix w (best m)) ⟨m₀, h₀⟩
    have good := (hbest m (Finset.mem_filter.1 hm)).1
    refine ⟨best m, ⟨⟨good.total, fun s hs => good.support s fun h => hs (Finset.mem_of_mem_erase h)⟩,
      good.nonneg⟩, fun d hd => ?_⟩
    obtain ⟨m', hm', le⟩ := descend hd
    exact (least m' hm').trans le

-- Project 01 · P.M77473 · lines 88–113 · adapted
/-- A shortest point makes a nonnegative angle with every direction into the hull. -/
theorem nearest [Nonempty σ] : ∃ c : σ → K, Convex Finset.univ c ∧
    ∀ t, mix w c ⬝ᵥ mix w c ≤ mix w c ⬝ᵥ w t := by
  classical
  obtain ⟨c, hc, short⟩ := exists_shortest w Finset.univ Finset.univ_nonempty
  refine ⟨c, hc, fun t => ?_⟩
  by_contra! bad
  have hv := vertex (K := K) (Finset.mem_univ t)
  have step (ε : K) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : mix w c ⬝ᵥ mix w c ≤
      (mix w c + ε • (w t - mix w c)) ⬝ᵥ (mix w c + ε • (w t - mix w c)) := by
    have := short (c + ε • (Pi.single t 1 - c)) ⟨⟨by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hc.total, hv.total]
      ring, fun s hs => absurd (Finset.mem_univ s) hs⟩, fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [mul_nonneg h0 (hv.nonneg s), mul_nonneg (sub_nonneg.2 h1) (hc.nonneg s)]⟩
    rwa [map_add, map_smul, map_sub, Fintype.linearCombination_apply_single, one_smul] at this
  generalize mix w c = β at *
  have slope : β ⬝ᵥ (w t - β) < 0 := by rw [dotProduct_sub]; linarith
  generalize w t - β = u at *
  have q := square_nonneg u
  -- A step of length ε changes the square by 2ε(β·u) + ε²(u·u).
  let ε := min 1 (-(β ⬝ᵥ u) / (u ⬝ᵥ u + 1))
  have pos : 0 < ε := lt_min one_pos (div_pos (by linarith) (by linarith))
  have small : ε * (u ⬝ᵥ u + 1) ≤ -(β ⬝ᵥ u) := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have := step ε pos.le (min_le_left _ _)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u β] at this
  nlinarith [mul_le_mul_of_nonneg_left small pos.le, mul_pos pos (neg_pos.2 slope), mul_pos pos pos]

/-- The angle condition is also sufficient, with a quantitative gap. -/
theorem gap {c d : σ → K} (angle : ∀ t, mix w c ⬝ᵥ mix w c ≤ mix w c ⬝ᵥ w t)
    (hd : Convex Finset.univ d) :
    mix w c ⬝ᵥ mix w c + (mix w d - mix w c) ⬝ᵥ (mix w d - mix w c) ≤ mix w d ⬝ᵥ mix w d := by
  have average : mix w c ⬝ᵥ mix w c ≤ mix w c ⬝ᵥ mix w d := by
    rw [Fintype.linearCombination_apply K w d, dotProduct_sum]
    calc mix w c ⬝ᵥ mix w c = ∑ s, d s * (mix w c ⬝ᵥ mix w c) := by
          rw [← Finset.sum_mul, hd.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => by
          rw [dotProduct_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (angle s) (hd.nonneg s)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (mix w d) (mix w c)]
  linarith

theorem point_unique {c d : σ → K} (hc : Convex Finset.univ c) (hd : Convex Finset.univ d)
    (angleC : ∀ t, mix w c ⬝ᵥ mix w c ≤ mix w c ⬝ᵥ w t)
    (angleD : ∀ t, mix w d ⬝ᵥ mix w d ≤ mix w d ⬝ᵥ w t) : mix w c = mix w d := by
  have h := gap w angleC hd
  have h' := gap w angleD hc
  have := square_nonneg (mix w d - mix w c)
  have := square_nonneg (mix w c - mix w d)
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (by linarith))

end RationalNearestPoint
