/- Reading edition
Proves projection-closure and FlatSubcone fold lemmas in complete CAT(0) cones. If
norm2 (x i) ≤ r and each x i projects to p onto closed convex cones containing other
prefix terms, bounds runningMean and uniform barycenters and proves convergence to p.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
open MetricCone CompleteCATZeroSpace

section Space
variable {X : Type} [MetricSpace X] [CompleteCATZeroSpace X]

theorem proj_closure_mem_of_dist_le {D L : Set X} (hC : NonemptyClosedConvexSet (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := proj_mem_and_pythagorean hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' hDistLe using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (hDistLe n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_proj_sq_eq_norm_sq_sub {K : Set X} (h : NonemptyClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = norm2 z ^ 2 - norm2 (proj K z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, (inner_proj_cone h hs z).1]; ring

theorem foldr_box_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_box_eq_of_perm {K : Set X} (h : FlatSubcone K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldr_box_mem h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.box_assoc2 hb ha hr, ← h.box_assoc2 ha hb hr, box_comm a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def HasCommonConeProjection (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, NonemptyClosedConvexSet K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem HasCommonConeProjection.dist_le2 (h : HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (dist_proj_le hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem HasCommonConeProjection.dist_runningMean_sq_le (h : HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) (n : ℕ) :
    dist (runningMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_iterMean_sq_le_div n (fun i _ => h.dist_le2 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (proj_mem_and_pythagorean hK (x (i + 1))).2 _ (iterMean_mem_convex hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem uniform_weights_nonneg_sum_eq_one (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem HasCommonConeProjection.gram_uniform_barycenter_le (h : HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    pairing2 (x i) (weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      pairing2 p (weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := uniform_weights_nonneg_sum_eq_one N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ proj_mem hK _
  set β := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := barycenter_mem _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have hDistBary : dist β β' ≤ r / (N + 1) := by
    refine (dist_barycenter_le _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.dist_le2 hr i
  have hNormLe : norm2 p ≤ r := by
    have h₁ := dist_proj_sq_eq_norm_sq_sub hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (normOf_nonneg _)).trans (hr i)
  have r₀ : 0 ≤ r := (normOf_nonneg _).trans hNormLe
  have h₁ := (inner_proj_cone hK hs (x i)).2 _ mem
  have h₂ := (inner_sub_le_norm_mul_dist (x i) β β').trans (mul_le_mul (hr i) hDistBary dist_nonneg r₀)
  have h₃ := (inner_sub_le_norm_mul_dist p β' β).trans (mul_le_mul hNormLe (dist_comm β β' ▸ hDistBary) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem HasCommonConeProjection.dist_uniform_barycenter_sq_le (h : HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) (N : ℕ) :
    dist (weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := uniform_weights_nonneg_sum_eq_one N
  obtain ⟨low, self⟩ := inner_barycenter_bounds _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : norm2 β ^ 2 ≤ pairing2 p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (pairing2 p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.gram_uniform_barycenter_le hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : norm2 p ^ 2 ≤ pairing2 β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (norm2 p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (inner_proj_cone hK hs (x i)).1]
  rw [dist_sq_eq_norm_sq_sub_inner, inner_comm p β] at *
  linarith

theorem HasCommonConeProjection.tendsto_uniform_barycenter (h : HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) :
    Tendsto (fun N : ℕ => weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.dist_uniform_barycenter_sq_le hr N)) small)

end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
