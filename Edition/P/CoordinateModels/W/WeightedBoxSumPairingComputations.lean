/- Reading edition
Shows bounded window weights, shift invariance under finite sums, cone membership of
generators, and explicit Gram pairings of weighted box sums, culminating in a lower bound
for divisibility-controlled linear combinations.
-/

module
public import P.CoordinateModels.D.DigitCombinationGradingsPart2
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombinationPart2
import P.PrimeCoordinates.I.IndependenceAndDeterminacy
import P.PrimeCoordinates.S.ScalingInvarianceOfAdmissibleWeightsPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DiagonalGenerators
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {γ γ' : ℝ → ℝ≥0}

theorem finite_bddAbove (h : isWindowWeight p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, hLamLowerBound⟩ := h.1.exists_uniform_bound
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ admissibleWindow p
  · exact hLamLowerBound μ ⟨by linarith [hμ.1], hμ.2.trans_le (half_le_self (by positivity))⟩
  · simp [h.2 μ hμ]

theorem zero_shift_invariant_finset_sum {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F}
    {Z : SampleDomain → Δ} {y : W.M.F} {s : Finset σ} {f : σ → Δ → Γ}
    (h : ∀ l ∈ s, ApproxShiftInvariant 0 x Z (f l) y) : ApproxShiftInvariant 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro E _ _; simp
  | insert a s ha ih =>
    intro E hE hi
    obtain ⟨shiftIndex, hi'⟩ := EquivariantIndependence.shift hE hi (f a)
    simp only [Finset.sum_insert ha, ← add_assoc]
    rw [dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) _ shiftIndex hi'),
      dist_le_zero.1 (h a (Finset.mem_insert_self a s) E hE hi), dist_self]

variable (S : Scheme2 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → SampleDomain → ZMod (p ^ n)} {j j' : σ → ℕ}

omit [W.IsDense] in
theorem cone_generators_stepLevel (hγ : isWindowWeight p γ) (hi : i ≤ n) (E : SampleDomain → ZMod (p ^ n)) :
    Cone (S.coneGenerators n E) (S.G γ n i E) := .gen (Or.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem partition_element_mem_cone (E : SampleDomain → ZMod (p ^ n)) : Cone (S.coneGenerators n E) (partitionValue W E) := .gen (Or.inr (Or.inr rfl))

variable (hDataZ : Uniform2 fun ω l => Z l ω)
include hDataZ

theorem gram_box_sums_eq_sum {x y : σ → W.M.F} (hx : ∀ l, Cone (S.coneGenerators n (Z l)) (x l))
    (hy : ∀ l, Cone (S.coneGenerators n (Z l)) (y l)) :
    pairing2 (coneSum Finset.univ x) (coneSum Finset.univ y) = ∑ l, pairing2 (x l) (y l) := by
  obtain ⟨K, hK, mem, -, hConeOrthogonal⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  rw [hK.inner_cone_sum_cone_sum (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ hk => hConeOrthogonal l k _ _ (Ne.symm hk) (hx l) (hy k)) (by simp)

theorem gram_weighted_box_sums (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    pairing2 (coneSum Finset.univ fun l => S.G γ n (j l) (Z l))
             (coneSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      logInner p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [gram_box_sums_eq_sum S hDataZ (fun l => cone_generators_stepLevel S hγ (hj l) _) (fun l => cone_generators_stepLevel S hγ' (hj' l) _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram γ γ' n _ _ _ hγ hγ' (hj l) (hj' l) ((nondegenerate_family_iff.1 hDataZ).1 l), mul_comm]

theorem gram_partition_weighted_box_sum (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) :
    pairing2 (partitionValue W fun ω l => Z l ω) (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      logIntegral p γ * ∑ l, (j l : ℝ) := by
  rw [partitionElement_eq_boxSum hDataZ Finset.univ (by simp [funext_iff]),
    gram_box_sums_eq_sum S hDataZ (fun l => partition_element_mem_cone S _) (fun l => cone_generators_stepLevel S hγ (hj l) _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram_partition_generator hγ (hj l) ((nondegenerate_family_iff.1 hDataZ).1 l), mul_comm]

theorem weighted_box_sum_polar_and_fixed (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) :
    InFixedPolar (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
      Invariant2 (fun ω l => Z l ω) (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨K, hK, mem, hN, -⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  exact hN _ (hK.finsetBoxSum_mem fun l _ => mem l _ (cone_generators_stepLevel S hγ (hj l) _))

theorem weighted_box_sum_reindex_embedding (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      coneSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) := by
  obtain ⟨K, hK, mem, -, -⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  exact hK.finsetBoxSum_embedding e (fun l => mem l _ (cone_generators_stepLevel S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.generator_zero_level hγ ((nondegenerate_family_iff.1 hDataZ).1 l)]

theorem shift_invariant_dvd_coordinate (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : ApproxShiftInvariant 0 (S.G γ n i) (fun ω l => Z l ω)
      (fun z => c * z l) (coneSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨χ, rfl⟩ := hc
  have hu := (nondegenerate_family_iff.1 hDataZ).1
  obtain ⟨K, hK, mem, hN, -⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  have hs := fun k => mem k _ (cone_generators_stepLevel S hγ (hj k) _)
  have of : determinedBy (Z l) fun ω l => Z l ω := fun _ _ h => congrFun h l
  rw [← Finset.insert_erase (Finset.mem_univ l),
    finset_box_sum_insert_of_flat hK (Finset.notMem_erase l _) fun k _ => hs k]
  refine ApproxShiftInvariant.box (S.up_symmetric hγ hi) (((S.up_symmetric hγ (hj l)).eqv.perm_apply_eq_of_fixes_torsion (hu l)).mono of)
    (hN _ (hK.finsetBoxSum_mem fun k _ => hs k)).2 fun E hE hi' => ?_
  dsimp only
  rw [S.generator_digit_relation_pow_mul hγ hi (hj l) (by omega : i ≤ j l + (i - j l)) χ E (Z l)
    (nondegenerate_pair_iff.2 ⟨hE, hu l, hi'.mono (EquivariantIndependence.factors_through_self E) of⟩), dist_self]

theorem linear_combination_gram_lower_bound (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : Uniform2 fun ω => ∑ l, c l * Z l ω) :
    i * logInner p γ γ ≤ pairing2 (S.G γ n i fun ω => ∑ l, c l * Z l ω)
      (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, hLamLowerBound⟩ := finite_bddAbove hγ
  have h := gram_lower_of_approx_shift (S.up_symmetric hγ hi) (S.generator_le_smul_partition hγ hLamLowerBound hi) hDataZ.1
    (f := fun z => ∑ l, c l * z l) hA (weighted_box_sum_polar_and_fixed S hDataZ hγ hj).2
    (zero_shift_invariant_finset_sum fun l _ => shift_invariant_dvd_coordinate S hDataZ hγ hj hi l (hc l))
  have sq := S.gram γ γ n i i _ hγ hγ hi hi hA
  rw [min_self, inner_self] at sq
  rw [zero_mul, sub_zero] at h
  rw [← sq]
  exact h

end AuxiliaryTheory.CoordinateModels.DiagonalGenerators
