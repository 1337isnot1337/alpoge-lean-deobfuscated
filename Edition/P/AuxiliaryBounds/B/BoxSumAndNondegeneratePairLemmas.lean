/- Reading edition
Develops box sums over finite sets with flat subcone interchange laws, nondegenerate pair
manipulations such as swapping and adding, and invariance of asymptotic distance under
renaming and independent perturbations.
-/

module

public import P.AuxiliaryBounds.M.MatrixInvariantFamilySumApproximations

import P.Auxiliary.M.MetricConeGramBasics
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (same_law_of_nondegenerate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry (gram_box_of_indep)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (prefixBarycenter finsetBoxSum_congr finsetBoxSum_empty asymptoticDist asymptotic_dist_le_dist asymptotic_dist_nonneg)
export _root_.AuxiliaryTheory.PrimeCoordinates (asymptotic_dist_triangle flat_subcone_two_generators norm_sq_add_asymptotic_dist_sq_le)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}

theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_empty u

theorem finsetBoxSum_congr {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v :=
  AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_congr h

theorem flat_of_flat_subcone {𝒦 : Set X} (h : FlatSubcone 𝒦) : IsBoxCone 𝒦 := h.toClosedCone

theorem box_box_comm2 {𝒦 : Set X} (h : FlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.box_box_comm2 ha hb hc hd

theorem finsetBoxSum_box {𝒦 : Set X} (h : FlatSubcone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ s, v i ∈ 𝒦) : coneSum s u ⊞₂ coneSum s v = coneSum s fun i => u i ⊞₂ v i :=
  (h.finsetBoxSum_box hu hWitness).symm

theorem frobenius_lift_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : prefixBarycenter u N = prefixBarycenter v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (prefixBarycenter x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (prefixBarycenter x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    CompleteCATZeroSpace.barycenter_variance_le _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (prefixBarycenter v N); have := s v (prefixBarycenter u N); rw [e, e] at *
  have := dist_comm (prefixBarycenter u N) (prefixBarycenter v N); have := @dist_nonneg _ _ (prefixBarycenter u N) (prefixBarycenter v N)
  exact dist_le_zero.1 (by nlinarith)

theorem eq_of_norm_le_and_sq_le_gram {x y : X} (h : norm2 x ≤ norm2 y) (h' : norm2 y ^ 2 ≤ pairing2 x y) : x = y :=
  MetricCone2.eq_of_norm_le_and_sq_le_gram (by nlinarith [pow_le_pow_left₀ (normOf_nonneg x) h 2])

end Cone

section Filtration2

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem finsetBoxSum_pair {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    coneSum {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold coneSum; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact box_comm _ _

theorem finsetBoxSum_split_pair (u : Fin 2 → M.F) : coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact finsetBoxSum_pair (by decide) u

theorem gram_smul_self_add (x y : M.F) (c : ℝ≥0) : pairing2 x (c • x ⊞₂ y) = c * norm2 x ^ 2 + pairing2 x y := by
  rw [(flat_subcone_two_generators x y).add (c • x) ⟨c, 0, by simp [box_zero]⟩ y ⟨0, 1, by simp [box_comm, box_zero]⟩
    x ⟨1, 0, by simp [box_zero]⟩, inner_smul_right2, inner_self]

theorem norm_sq_add_asymptotic_dist_sq_le_of_limit {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (prefixBarycenter x) atTop (𝓝 x₀))
    (hy : Tendsto (prefixBarycenter y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ approxSystem approxLevel, Filtration2.IsOpposite approxSystem approxLevel ∧ (∀ i ≤ N, Filtration2.CancelsOnSteps approxSystem approxLevel (y i) ∧ ControlledApprox approxSystem (x i) (y i)) ∧
      asymptoticDist Ξ x₀ y₀ ≤ asymptoticDist approxSystem x₀ y₀) : norm2 x₀ ^ 2 + asymptoticDist Ξ x₀ y₀ ^ 2 ≤ norm2 y₀ ^ 2 := by
  have key : ∀ N, norm2 (prefixBarycenter x N) ^ 2 +
      max (asymptoticDist Ξ x₀ y₀ - dist x₀ (prefixBarycenter x N) - dist (prefixBarycenter y N) y₀) 0 ^ 2 ≤ norm2 (prefixBarycenter y N) ^ 2 :=
      fun N => by
    obtain ⟨approxSystem, approxLevel, ho, hk, hle⟩ := h N
    have b := norm_sq_add_asymptotic_dist_sq_le ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, prefixBarycenter (fun i => z (min i N)) N = prefixBarycenter z N := fun z =>
      frobenius_lift_congr fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (asymptoticDist Ξ x₀ y₀ - dist x₀ (prefixBarycenter x N) - dist (prefixBarycenter y N) y₀) 0 ≤
        asymptoticDist approxSystem (prefixBarycenter x N) (prefixBarycenter y N) := max_le (by
          linarith [asymptotic_dist_triangle approxSystem x₀ (prefixBarycenter x N) y₀, asymptotic_dist_triangle approxSystem (prefixBarycenter x N) (prefixBarycenter y N) y₀,
            asymptotic_dist_le_dist approxSystem x₀ (prefixBarycenter x N), asymptotic_dist_le_dist approxSystem (prefixBarycenter y N) y₀]) (asymptotic_dist_nonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (asymptotic_dist_nonneg Ξ x₀ y₀)] at this

end Filtration2

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem exists_renaming_of_fiberCount_eq {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 (Locality.same_law_of_nondegenerate h h')

theorem nondegenerate_comp_equiv {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) : Uniform2 (e ∘ E) :=
  Locality.nondegenerate_comp_equiv h e

theorem indep_of_nondegenerate_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Indep E E' :=
  (nondegenerate_pair_iff.1 h).2.2

theorem nondegenerate_fst_of_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E := (nondegenerate_pair_iff.1 h).1

theorem nondegenerate_snd_of_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E' :=
  (nondegenerate_pair_iff.1 h).2.1

theorem nondegenerate_pair_swap {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 (pair2 E' E) :=
  Locality.nondegenerate_comp_equiv h (Equiv.prodComm Γ Δ)

theorem nondegenerate_pair_add_left [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 E fun ω => E ω + E' ω) :=
  Locality.nondegenerate_comp_equiv h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem nondegenerate_pair_right_add [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 E' fun ω => E ω + E' ω) :=
  Locality.nondegenerate_comp_equiv h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem indep_coord_complement {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → Γ}
    (h : Uniform2 fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (nondegenerate_pair_iff.1 (Locality.nondegenerate_comp_equiv h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : EquivariantModel K}

theorem asymptotic_dist_smul_renaming (g : RenamingGroup) (Ξ x y : W.M.F) : asymptoticDist (g • Ξ) (g • x) (g • y) = asymptoticDist Ξ x y := by
  simp only [asymptoticDist, EquivariantModel.smul_eq_actOn]
  congr 1; funext t
  rw [← W.actOn_smul, ← W.actOn_add, ← W.actOn_add, (W.isometry_actOn g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem gram_add_eq_right_of_indep_fixed_polar {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x)
    (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u :=
  DigitPartitionGeometry.gram_box_of_indep h hN hx hy hu

theorem asymptotic_dist_add_indep_fixed_polar {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z' Z) {Ξ targetElement x y : W.M.F} (hN : InFixedPolar targetElement)
    (hStepFixed : Invariant2 Z' targetElement) (hOpposite6 : Invariant2 Z Ξ) (hx : Invariant2 Z x) (hy : Invariant2 Z y) :
    asymptoticDist (Ξ ⊞₂ targetElement) x y = asymptoticDist Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have ht : Invariant2 Z (t • Ξ) := c.smul t Ξ hOpposite6
  have ht' : Invariant2 Z' (t • targetElement) := (stabilizer_fixed_closed_subcone (X := W.M.F) Z').1.smul t targetElement hStepFixed
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, Invariant2 Z z → z ⊞₂ t • (Ξ ⊞₂ targetElement) = t • targetElement ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box, box_comm z, box_comm (t • Ξ) (t • targetElement), ← (dist_box_and_assoc_of_indep h hN' ht' ht hz).2,
      box_comm (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (dist_box_and_assoc_of_indep h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
