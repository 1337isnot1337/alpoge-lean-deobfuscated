/- Reading edition
Bounds the archimedean height of an element of bounded pole order through its conjugates,
using bounds on coefficients of traces of its powers, both absolutely and relative to the
height itself.
-/

module
public import P.Arithmetic.A.ArchimedeanFrameEvaluationBounds
public import P.Arithmetic.R.RootBoundsFromPowerSums

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem exists_conjugates_attaining_height {D n : ℕ} {u : K} (hu : η.HasPoleBound2 D u) (hn : η.degree3 ≤ n) :
    ∃ (z : Fin η.degree3 → ℂ) (a₀ : Fin η.degree3), η.matrixHeight v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.degree3 → ∀ M : ℝ, (∀ i, v ((η.tracePoly (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) u
  have hmem := hφ₀
  simp only [boundedBranchEmbeddings, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, hIndexLe, hjWitness2⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := exists_embeddings_trace_charpoly η v.embedding (transcendental_node j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ hjWitness2
  have hPhiMemUnion : ∀ a, φ a ∈ η.boundedBranchEmbeddings v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 hIndexLe) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact norm_le_matrixHeight (hPhiMemUnion a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.tracePoly (u ^ (j + 1))).map v.embedding).eval (scaledLiouvilleFraction j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have hSuccMulDLe : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine norm_eval_le_of_coeff_bound3 ((natDegree_map_le).trans (hb.tracePoly_natDegree_le.trans hSuccMulDLe)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem height_le_of_trace_coeff_bound {D n : ℕ} {u : K} (hu : η.HasPoleBound2 D u) (hn : η.degree3 ≤ n) {A : ℝ}
    (h : ∀ j, j < η.degree3 → ∀ i, v ((η.tracePoly (u ^ (j + 1))).coeff i) ≤ A) :
    η.matrixHeight v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := exists_conjugates_attaining_height (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.degree_pos5 0)
  rw [hsup]
  refine (root_norm_le_of_power_sums z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem height_le_of_relative_trace_bound {D n : ℕ} {u : K} (hu : η.HasPoleBound2 D u) (hn : η.degree3 ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.degree3 → ∀ i, v ((η.tracePoly (u ^ (j + 1))).coeff i) ≤ δ * η.matrixHeight v B u ^ j) :
    η.matrixHeight v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := exists_conjugates_attaining_height (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.degree_pos5 0).trans (by simp))
  rw [hsup]
  refine (max_root_le_of_relative_power_sums z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.degree3 := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
