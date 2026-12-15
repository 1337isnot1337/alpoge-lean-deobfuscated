/- Reading edition
Constructs an isometry-invariant center for bounded sets. Deduces that group actions with
a bounded orbit have nearby fixed points, and that finite group averages equal projection
onto the fixed-point set.
-/

module

public import P.Auxiliary.W.WeightedBarycenterPropertiesPart2
import P.Auxiliary.U.UniformlyConvexMinimization

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

private theorem bddAbove_sq_dist_of_bounded {S : Set X} {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) (y : X) :
    BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := by
  refine ⟨(r + dist x y) ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle (s : X) x y, h s s.2]) 2

theorem exists_invariant_center_of_bounded {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧
      ∀ K, ClosedConvexSet K → S ⊆ K → c ∈ K := by
  obtain ⟨x0, hx0⟩ := ne
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  set f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have hLeSup : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y s hs => le_ciSup (bddAbove_sq_dist_of_bounded h y) ⟨s, hs⟩
  have hFLeOfDistSqLe : ∀ y a, (∀ s ∈ S, dist s y ^ 2 ≤ a) → f y ≤ a := fun y a ha =>
    ciSup_le fun s => ha s s.2
  have sc : IsUniformlyConvex f := fun y z t ht => hFLeOfDistSqLe _ _ fun s hs => by
    nlinarith [dist_sq_interp_le y z s ht, hLeSup y s hs, hLeSup z s hs, ht.1, ht.2]
  have cl : ∀ a, IsClosed {y | f y ≤ a} := fun a => by
    simp only [f, fun y => ciSup_le_iff (a := a) (bddAbove_sq_dist_of_bounded h y), Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  have hFNonneg : ∀ y, 0 ≤ f y := fun y => Real.iSup_nonneg fun s => sq_nonneg _
  obtain ⟨c, -, hc⟩ := IsUniformlyConvex.exists_strict_minimizer ClosedConvexSet.univ2 sc cl hFNonneg
  have hUniqueMin : ∀ y, f y ≤ f c → c = y := fun y hy =>
    eq_of_dist_sq_nonpos (by linarith [hc y trivial])
  refine ⟨c, fun s hs => ?_, fun e he => (hUniqueMin _ (hFLeOfDistSqLe _ _ fun s hs => ?_)).symm,
    fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := hFLeOfDistSqLe x _ fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    nlinarith [hLeSup c s hs, hc x trivial, sq_nonneg (dist c x), dist_nonneg (x := s) (y := c),
      dist_nonneg.trans (h x0 hx0)]
  · obtain ⟨s', hs', rfl⟩ : s ∈ e '' S := by rwa [he]
    simpa [e.dist_eq] using hLeSup c s' hs'
  · obtain ⟨hp, hPointSpec⟩ := proj_mem_and_pythagorean hK c
    refine hUniqueMin _ (hFLeOfDistSqLe _ _ fun s hs => ?_) ▸ hp
    have := hLeSup c s hs
    rw [dist_comm] at this ⊢
    linarith [hPointSpec s (hSK hs), sq_nonneg (dist c (proj K c))]

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem exists_fixedPoint_mem_of_orbit_subset {K : Set X} (hK : ClosedConvexSet K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hd, hfix, hc⟩ := exists_invariant_center_of_bounded (S := Set.range fun g : G => g • x)
    ⟨x, 1, one_smul G x⟩ (x := x) (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hc K hK (by rintro _ ⟨g, rfl⟩; exact hx g),
    fun g => hfix (IsometryEquiv.constSMul g) ?_, ?_⟩
  · exact MulAction.smul_orbit g x
  · simpa [dist_comm] using hd x ⟨1, one_smul G x⟩

theorem exists_fixedPoint_of_bounded_orbit (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp, hd⟩ := exists_fixedPoint_mem_of_orbit_subset (G := G) ClosedConvexSet.univ2 x r (fun _ => trivial) h
  exact ⟨p, hp, hd⟩

theorem closed_convex_set_fixed_points2 (h : (MulAction.fixedPoints G X).Nonempty) :
    ClosedConvexSet (MulAction.fixedPoints G X) where
  closed := by
    simp only [MulAction.fixedPoints, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  convex x hx y hy t ht := MulAction.mem_fixedPoints.mpr fun g => by
    rw [smul_geodesic g x y ht, MulAction.mem_fixedPoints.mp hx g, MulAction.mem_fixedPoints.mp hy g]
  ne := h

theorem orbit_barycenter_eq_proj_fixedPoints [Nonempty X] [Fintype G] (y : X) :
    weightedBarycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp [hn]
  have hm := barycenter_variance_le_any Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  set b := weightedBarycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
  have hfix : b ∈ MulAction.fixedPoints G X := MulAction.mem_fixedPoints.mpr fun g => by
    have he := barycenter_reindex Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
      h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact (isometry_barycenter Finset.univ _ (fun g => g • y) h0 h1 (isometry_smul X g)).trans he
  have hF := closed_convex_set_fixed_points2 ⟨b, hfix⟩
  have avg : ∀ p ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist p (g • y) ^ 2 = dist p y ^ 2 := fun p hp => by
    have hg : ∀ g : G, dist p (g • y) = dist p y := fun g => by
      rw [← dist_smul g p y, MulAction.mem_fixedPoints.mp hp g]
    simp [hg, hn]
  rw [avg b hfix, avg _ (proj_mem hF y)] at hm
  refine eq_proj_of_dist_le hF hfix ?_
  rw [dist_comm y b, dist_comm y]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hm

end AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
