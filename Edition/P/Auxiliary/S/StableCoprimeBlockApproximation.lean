/- Reading edition
Under a stability bound for congruent perturbations, produces disjoint coordinate
stabilizers and fixed points at coprime squarefree levels of fixed depth lying within a
prescribed distance of the combined vector.
-/

module

public import P.Auxiliary.C.CongruentFamilyDistanceBound
public import P.Auxiliary.C.CoprimeBlockFixedPointApproximation
import P.Auxiliary.U.UniformResiduesToStabilizers

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Approximation13
open ExpBounds
variable {R : GrowthScale} {σ : Type} [Fintype σ]

def shiftedLogWidths (R : GrowthScale) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem tower_constants_of_shift_range (z : σ → ℕ → ℝ) (α : σ) : HeightModel.TowerConstants2 R (shiftedLogWidths R z) (z α) :=
  fun k => ⟨(α, k), rfl⟩

def BoundedTensorSublattice (W : HeightModel R) (Z : σ → IntegerProcess) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0)
    (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → IntegerProcess), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) → W.Good (shiftedLogWidths R z) P →
    R.JointBoxLaw Z₂ z → (∀ α, R.CompatibleOrder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem exists_congruence_stabilizers {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {m : ℕ} {u : Fin m → ℕ → ℕ}
    (h0 : ∀ b i, 0 < u b i) {w : ℝ} (hw : 0 < w)
    (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.budget (z α)) :
    ∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.CompatibleOrder (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have two := Filter.eventually_all.2 fun b => eventually_two_le_of_pos_log_limit hw (hu b)
  refine exists_stabilizers_of_uniform_residues h.1 (fun b α i => u b i ^ k α) (two.mono fun i hi => ⟨fun b α =>
    (hi b).trans (Nat.le_self_pow (hk α).ne' _), fun α b b' hb => (hcop i hb).pow _ _⟩) ?_
  have hSumK α := tendsto_log_prod_pow_div_J Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumK
  exact h.modular_uniform_below_budget _ (fun α i => Finset.prod_pos fun b _ => pow_pos (h0 b i) _)
    (fun α => batched_rep_of_log_div_J_tendsto (hSumK α)) fun α => .inr ((GrowthScale.ultralimit_eq_of_tendsto (hSumK α)).trans_lt (ht α))

theorem exists_fixed_point_approx (W : HeightModel R) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : BoundedTensorSublattice W Z z k a e) {Ps : ℕ → Finset ℕ}
    (hPsSubset : ∀ i, Ps i ⊆ R.joinShiftedUnit i)
    (hGrowth18 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good (shiftedLogWidths R z) P)
    (ok : (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R) (G : Subgroup ProjectiveVarieties2)
    (hG : ∀ g ∈ G, ∀ α, R.CompatibleOrder (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ (W.K Z a)) ≤ e := by
  have (𝔭 : Place2) : IsIsometricSMul G (W.B 𝔭) := ⟨fun g => isometry_smul (W.B 𝔭) (g : ProjectiveVarieties2)⟩
  obtain ⟨p, hp, hd⟩ := CompleteCATZeroSpace.exists_fixedPoint_of_bounded_orbit (G := G) (W.ν _ (W.K Z a)) e fun g => by
    rw [Subgroup.smul_def, ← W.actOn _ _ _ ok, W.smul_combination _ _ _ fun α => ⟨_, h.coordinate2 α⟩]
    refine W.dist_prod_place_map_le _ _ _ e (fun i P hP => (Finset.mem_filter.1 (hPsSubset i hP)).2) ok fun P hP => ?_
    exact (dist_comm _ _).trans_le <| st P _ (hP.mono fun i hi => hPsSubset i hi) (hGrowth18 P hP)
      (h.smul g) fun α => compatible_order_of_eventually_dvd (hG g g.2 α)
        (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => hp ⟨g, hg⟩, hd⟩

theorem exists_coprime_block_fixed_points {a' b c : ℕ → ℕ} (W : HeightEstimateModel R a' b c) {Z : σ → IntegerProcess} {z}
    (h : R.JointBoxLaw Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0} {e : ℝ}
    (st : BoundedTensorSublattice W.toHeightModel Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.budget (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))),
      (∀ β, (Place2.fin (u β)).withinBounds R ∧ (Place2.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h𝒢, hm, hg⟩ := W.good (shiftedLogWidths R z) (Set.countable_range _)
  obtain ⟨Ps, hs, hdis, -, hr⟩ := R.exists_disjoint_prime_products 𝒢 h𝒢 hm (fun _ => 1)
    ⟨0, .of_forall fun _ => by simp⟩ (fun _ => one_pos) m hw
  have pr β i P (hP : P ∈ Ps β i) : P.Prime := (Finset.mem_filter.1 (h𝒢 i (hs β i hP))).2
  have hCoprime i β β' (hNonzero : β ≠ β') : Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) :=
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ => (Nat.coprime_primes
      (pr β i P hP) (pr β' i Q hQ)).2 fun e => Finset.disjoint_left.1 (hdis i hNonzero) hP (e ▸ hQ)
  obtain ⟨H, hH, hc⟩ := exists_congruence_stabilizers h (fun β i => Finset.prod_pos fun P hP => (pr β i P hP).pos)
    hw hr hCoprime hk ht
  choose K hK using hH.exists_subgroup
  choose pt hCoeffBound15 hd using fun β => exists_fixed_point_approx W.toHeightModel h st (fun i => (hs β i).trans (h𝒢 i))
    (fun P hP => hg P (hP.mono fun i hi => hs β i hi)) (fin_within_bounds_of_pos_log_limit hw (hr β)) (K β)
    fun g hg => hc β g (Set.ext_iff.1 (hK β) g |>.1 hg)
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨fin_within_bounds_of_pos_log_limit hw (hr β), GrowthScale.ultralimit_eq_of_tendsto (hr β)⟩,
    hCoprime, fun β i => Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ ne =>
      Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (pr β i P hP) (pr β i Q hQ)).2 ne))
      fun P hP => (pr β i P hP).prime.squarefree,
    ⟨H, hH, fun β g hg => hCoeffBound15 β g (Set.ext_iff.1 (hK β) g |>.2 hg)⟩, hd⟩

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Approximation13
