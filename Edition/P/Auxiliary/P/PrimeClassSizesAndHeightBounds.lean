/- Reading edition
For B > 0, disjoint-block invariance, class sizes ≤ a, BoxDefectLowerBound C, and grid
error ≤ ε, bounds -adjustedFiltrationDegree ν z via midpoint maximizers and centered norm.
-/

module

public import P.Auxiliary.M.MidpointSplittingEnergyConcavity
public import P.Auxiliary.M.MidpointMaximizersNearFixedPoints

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace MidpointSplitting
variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : finiteRenamingGroup CoordSlot) : A.LocalPointData :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.height_smul_origin_fixed ℓ g _).1.trans (ν.relativeVolume_eq_zero ℓ)⟩
def restrictToClasses (s : Finset (Fin B)) : A.LocalPointData := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.relativeVolume_eq_zero⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) IntegrableChain.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem size_nonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem size_move (g : finiteRenamingGroup CoordSlot) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.height_smul_origin_fixed ℓ g (ν.n ℓ)).2]; rfl

theorem restrict_univ2 : restrictToClasses ν c .univ = ν := by simp [restrictToClasses]

theorem height_move_modular_action (g : finiteRenamingGroup CoordSlot) (hy : A.isFiniteBasic y) :
    d.adjustedFiltrationDegree (move ν g) (A.toEquivariantModel.actOn g y) = d.adjustedFiltrationDegree ν y := by
  rw [DegreeTheory.adjustedFiltrationDegree, DegreeTheory.adjustedFiltrationDegree, d.D_actOn g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeData_actOn ℓ g y y _).2)

theorem height_modular_action_of_fixed {g : finiteRenamingGroup CoordSlot} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ =
    ν.n ℓ) (hy : A.isFiniteBasic y) :
    d.adjustedFiltrationDegree ν (A.toEquivariantModel.actOn g y) = d.adjustedFiltrationDegree ν y := by
  rw [← height_move_modular_action d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem bounds_modular_action (g : finiteRenamingGroup CoordSlot) {δ R : ℝ} (h : GridBounded y δ R) :
    GridBounded (A.toEquivariantModel.actOn g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem center_modular_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) :
    (A.toEquivariantModel.actOn g y).centerByFirstMoment = A.toEquivariantModel.actOn g y.centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, A.toEquivariantModel.firstMoment_actOn]; rfl

theorem norm_centered_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) :
    norm2 (A.toEquivariantModel.actOn g y).centerByFirstMoment = norm2 y.centerByFirstMoment := by
  rw [center_modular_action, norm2, norm2, ← (A.toEquivariantModel.isometry_actOn g).dist_eq y.centerByFirstMoment 0,
      A.toEquivariantModel.actOn_zero]

theorem local_pairing_sub_le_dist_mul (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.centerByFirstMoment z.centerByFirstMoment * dist (ν.n ℓ) IntegrableChain.o := by
  have := ((A.pl ℓ).centeredLift_bounds y z).2.2.2.2 _ _ (ν.relativeVolume_eq_zero ℓ) (A.pl ℓ).height_origin
  rw [(A.pl ℓ).busemann_origin, (A.pl ℓ).busemann_origin, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem neg_height_restrict_le (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.isFiniteBasic y) :
    -d.adjustedFiltrationDegree (restrictToClasses ν c s) y ≤ B * a * norm2 y.centerByFirstMoment := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) IntegrableChain.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have hFilteredLogSumLe : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) IntegrableChain.o * Real.log ℓ) * norm2 y.centerByFirstMoment := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_prime_nonneg ℓ)) (normOf_nonneg _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).abs_busemann_le y (ν.n ℓ))) (log_prime_nonneg ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (normOf_nonneg y.centerByFirstMoment)
  rw [DegreeTheory.adjustedFiltrationDegree]
  simp only [restrictToClasses]
  linarith [d.D_nonneg hy]

theorem objective_sub_erase_eq_sum (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    energy d (restrictToClasses ν c .univ) Λ y - energy d (restrictToClasses ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [energy, DegreeTheory.adjustedFiltrationDegree, restrictToClasses, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem objective_erase_difference_le (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (energy d (restrictToClasses ν c .univ) Λ y - energy d (restrictToClasses ν c (Finset.univ.erase i)) Λ y) -
      (energy d (restrictToClasses ν c .univ) Λ z - energy d (restrictToClasses ν c (Finset.univ.erase i)) Λ z) ≤
          a * dist y.centerByFirstMoment z.centerByFirstMoment := by
  rw [objective_sub_erase_eq_sum, objective_sub_erase_eq_sum, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (local_pairing_sub_le_dist_mul ν ℓ y z) (log_prime_nonneg ℓ)
  linarith

theorem stabilizer_antitone {I J : Finset CoordSlot} (h : I ⊆ J) : classPreservingRenamings (agreeOn J) ≤
    classPreservingRenamings (agreeOn I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem objective_restrict_modular_action {I : Fin B → Finset CoordSlot} (fixed : ∀ ℓ ∈ ν.supp,
    ∀ h ∈ classPreservingRenamings (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : finiteRenamingGroup CoordSlot} (hg : g ∈ classPreservingRenamings
        (agreeOn (s.biUnion I))) (hy : A.isFiniteBasic y) :
    energy d (restrictToClasses ν c s) Λ (A.toEquivariantModel.actOn g y) = energy d (restrictToClasses ν c s) Λ y := by
  rw [energy, energy, norm_centered_action, height_modular_action_of_fixed d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (stabilizer_antitone (Finset.subset_biUnion_of_mem I hs) hg)

theorem exists_midpoint_splitting_bound [NeZero B] {I : Fin B → Finset CoordSlot} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ classPreservingRenamings (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ ExtendedGridPoint A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.adjustedFiltrationDegree ν z ≤ Λ / 2 * norm2 z.centerByFirstMoment ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ ExtendedGridPoint A δ (r * δ), energy d (restrictToClasses ν c s) Λ y ≤ B * a *
      norm2 y.centerByFirstMoment := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (neg_height_restrict_le d ν c ha s hy.1)
  have hMidpointBound : ∀ s, MidpointBound (ExtendedGridPoint A δ (r * δ)) Filtration2.centerByFirstMoment Λ ε (energy d
      (restrictToClasses ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (norm_centerByFirstMoment_le_of_grid (mass_eq_one A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := exists_midpoint_energy_bound d (restrictToClasses ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, hQSpec⟩ := exists_near_maximizer_near_fixedPoint (X := A.M.F) ⟨0, A.toEquivariantModel.actOn_zero⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.actOn g, bounds_modular_action g hy.2⟩) center_modular_action hΛ hε a0 hMidpointBound
    (fun s g hg y hy => objective_restrict_modular_action d ν c fixed Λ s hg hy.1) fun i y _ z _ =>
        objective_erase_difference_le d ν c ha Λ i y z
  have small : norm2 y.centerByFirstMoment ≤ dist y.centerByFirstMoment q := by
    have := Filtration2.dist_centerByFirstMoment_le (mass_eq_one A) y.centerByFirstMoment q
    rwa [Filtration2.centerByFirstMoment_idempotent (mass_eq_one A), A.centerByFirstMoment_eq_zero_of_invariant q hq] at this
  refine ⟨norm2 y.centerByFirstMoment, (pow_le_pow_left₀ (normOf_nonneg _) small 2).trans (by simpa using hQSpec), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [restrict_univ2, energy] at this
  linarith

end MidpointSplitting
end AuxiliaryTheory
