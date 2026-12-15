/- Reading edition
Studies local point data under finite renaming groups, proving invariance of sizes and
adjusted degrees, Lipschitz bounds on energy differences, and combines these estimates to
bound the adjusted degree near a grid.
-/

module
public import P.Auxiliary.E.EvenOddHalvingEnergyConvexity
public import P.Auxiliary.M.MidpointBoundApproximateMaximizers

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace MidpointSplitting
variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : finiteRenamingGroup CoordSlot) : A.LocalPointData :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.height_smul_origin_fixed ℓ g _).1.trans (ν.volume3 ℓ)⟩
def coordinateSubmodule (s : Finset (Fin B)) : A.LocalPointData := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.volume3⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ImportedChain.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem size_nonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem size_move (g : finiteRenamingGroup CoordSlot) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) ImportedChain.o * _ = _
  conv_lhs => rw [← (A.height_smul_origin_fixed ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem restrict_univ2 : coordinateSubmodule ν c .univ = ν := by
  cases ν
  simp [coordinateSubmodule]

theorem height_move_modular_action (g : finiteRenamingGroup CoordSlot) (hy : A.isFiniteBasic y) : d.adjustedD (move ν g) (A.toEquivariantModel.modularAction g y) = d.adjustedD ν y := by
  simp only [DegreeTheory.adjustedD, move, d.D_modularAction g hy, (A.placeData_actOn _ g y y _).2]

theorem height_modular_action_of_fixed {g : finiteRenamingGroup CoordSlot} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.isFiniteBasic y) :
    d.adjustedD ν (A.toEquivariantModel.modularAction g y) = d.adjustedD ν y := by
  simp only [DegreeTheory.adjustedD, d.D_modularAction g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.placeData_actOn ℓ g y y _).2]

theorem bounds_modular_action (g : finiteRenamingGroup CoordSlot) {δ R : ℝ} (h : GridBounded y δ R) : GridBounded (A.toEquivariantModel.modularAction g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toEquivariantModel.actOn_step, A.toEquivariantModel.actOn_step, h1 a]
  · rw [A.toEquivariantModel.actOn_step, h2]
    exact SubmoduleModel.Hom.app_top _
  · rw [A.toEquivariantModel.actOn_step, h3 a ha]
    exact SubmoduleModel.Hom.app_bot _

theorem truncation_modular_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : (A.toEquivariantModel.modularAction g y).center2 = A.toEquivariantModel.modularAction g y.center2 := by
  show (A.toEquivariantModel.modularAction g y).translate2 (-(A.toEquivariantModel.modularAction g y).mean2) = _
  rw [A.toEquivariantModel.degree_actOn, ← A.toEquivariantModel.actOn_shift]
  rfl

theorem norm_truncation_modular_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : norm2 (A.toEquivariantModel.modularAction g y).center2 = norm2 y.center2 := by
  rw [truncation_modular_action]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toEquivariantModel.actOn_zero g]
  exact (A.toEquivariantModel.isometry_actOn g).dist_eq _ _

theorem local_pairing_sub_le_dist_mul (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.center2 z.center2 * dist (ν.n ℓ) ImportedChain.o := by
  have h := ((A.pl ℓ).center_properties y z).2.2.2.2 (ν.n ℓ) ImportedChain.o (ν.volume3 ℓ) (A.pl ℓ).height_origin
  rw [(A.pl ℓ).busemann_origin, (A.pl ℓ).busemann_origin, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem neg_height_restrict_le (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.isFiniteBasic y) :
    -d.adjustedD (coordinateSubmodule ν c s) y ≤ B * a * norm2 y.center2 := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) ImportedChain.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have hLogPlaceBound : ∀ ℓ ∈ (coordinateSubmodule ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      norm2 y.center2 * (dist (ν.n ℓ) ImportedChain.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).abs_busemann_le y (ν.n ℓ)), log_prime_nonneg ℓ]
  have sub : ∑ ℓ ∈ (coordinateSubmodule ν c s).supp, dist (ν.n ℓ) ImportedChain.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)).trans tot
  have := Finset.sum_le_sum hLogPlaceBound
  rw [← Finset.mul_sum] at this
  simp only [DegreeTheory.adjustedD, coordinateSubmodule] at *
  nlinarith [d.D_nonneg hy, normOf_nonneg y.center2]

theorem objective_sub_erase_eq_sum (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    energy d (coordinateSubmodule ν c .univ) Λ y - energy d (coordinateSubmodule ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [energy, DegreeTheory.adjustedD, coordinateSubmodule, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem objective_erase_difference_le (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (energy d (coordinateSubmodule ν c .univ) Λ y - energy d (coordinateSubmodule ν c (Finset.univ.erase i)) Λ y) -
      (energy d (coordinateSubmodule ν c .univ) Λ z - energy d (coordinateSubmodule ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.center2 z.center2 := by
  rw [objective_sub_erase_eq_sum, objective_sub_erase_eq_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.center2 z.center2 * (dist (ν.n ℓ) ImportedChain.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (local_pairing_sub_le_dist_mul ν ℓ y z) (log_prime_nonneg ℓ)
          linarith
    _ = size ν c i * dist y.center2 z.center2 := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.center2 z.center2 := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem stabilizer_antitone {I J : Finset CoordSlot} (h : I ⊆ J) : diagonal_equalizer_stable (agreeOn J) ≤ diagonal_equalizer_stable (agreeOn I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem objective_restrict_modular_action {I : Fin B → Finset CoordSlot} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : finiteRenamingGroup CoordSlot} (hg : g ∈ diagonal_equalizer_stable (agreeOn (s.biUnion I))) (hy : A.isFiniteBasic y) :
    energy d (coordinateSubmodule ν c s) Λ (A.toEquivariantModel.modularAction g y) = energy d (coordinateSubmodule ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (coordinateSubmodule ν c s).supp, g • (coordinateSubmodule ν c s).n ℓ = (coordinateSubmodule ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (stabilizer_antitone (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [energy, height_modular_action_of_fixed d _ fix hy, norm_truncation_modular_action]

theorem finite_bddAbove [NeZero B] {I : Fin B → Finset CoordSlot} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ ExtendedGridPoint A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.adjustedD ν z ≤ Λ / 2 * norm2 z.center2 ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (size_nonneg ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ ExtendedGridPoint A δ (r * δ), energy d (coordinateSubmodule ν c s) Λ y ≤ B * a * norm2 y.center2 := fun s y
      hy => by
    have := neg_height_restrict_le d ν c ha s hy.1
    simp only [energy]
    nlinarith [normOf_nonneg y.center2]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := exists_near_maximizer_near_fixedPoint (X := A.M.F)
    ⟨0, fun g => (A.toEquivariantModel.smul_eq_actOn g 0).trans (A.toEquivariantModel.actOn_zero g)⟩ hI ⟨z, hz⟩
    (π := Filtration2.center2) (fun g y hy => by
      rw [A.toEquivariantModel.smul_eq_actOn]
      exact ⟨hy.1.modularAction g, bounds_modular_action g hy.2⟩)
    (fun g y => by rw [A.toEquivariantModel.smul_eq_actOn, A.toEquivariantModel.smul_eq_actOn, truncation_modular_action]) hΛ hε ha0
    (Ψ := fun s => energy d (coordinateSubmodule ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (norm_truncation_le2 (mass_eq_one A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := exists_midpoint_energy_bound d (coordinateSubmodule ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toEquivariantModel.smul_eq_actOn]; exact objective_restrict_modular_action d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => objective_erase_difference_le d ν c ha Λ i y w)
  have q0 : q.center2 = 0 := A.truncation_eq_zero_of_invariant q fun g => (A.toEquivariantModel.smul_eq_actOn g q).symm.trans (hq g)
  have hNormLeDist : norm2 y.center2 ≤ dist y.center2 q := by
    have := Filtration2.dist_truncation_le (mass_eq_one A) y.center2 q
    rwa [Filtration2.truncation_idempotent (mass_eq_one A), q0] at this
  refine ⟨norm2 y.center2, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (normOf_nonneg _) hNormLeDist 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [energy, restrict_univ2] at h1 h2
    nlinarith [normOf_nonneg y.center2]

end MidpointSplitting
end AuxiliaryTheory
