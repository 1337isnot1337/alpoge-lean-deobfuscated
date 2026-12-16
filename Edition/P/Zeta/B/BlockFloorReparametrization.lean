/- Reading edition
Defines the block floor reparametrization x ↦ b·⌊(x/κ+R+θ)/b⌋ and proves it is monotone
with bounded deviation, enabling composed jet filtrations.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def blockFloor (κ : ℝ) (b radius8 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + radius8 + θ) / b⌋

theorem block_floor_frobenius_data {κ : ℝ} (hκ : 0 < κ) (b radius8 : ℕ) (θ : ℝ) : Filtration2.MonotoneWithLinearGrowth (blockFloor κ b radius8 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + radius8 + |θ| + b, fun x => ?_⟩⟩
  · unfold blockFloor
    gcongr
  · unfold blockFloor
    set y : ℝ := x / κ + radius8 + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + radius8 + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + radius8| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(radius8 : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + radius8 + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ radius8)]
    have h4 : 0 ≤ ((radius8 : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have hOneDivKappaNonneg : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def jetFiltration2 (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b radius8 : ℕ) (θ : ℝ)
    (q : ℕ) : Filtration2 (M.Sub (Fin q)) :=
  Filtration2.comp (blockFloor κ b radius8 θ) (block_floor_frobenius_data hκ b radius8 θ) (c.jets g hg q)

def composeLeft (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b radius8 : ℕ) (θ : ℝ)
    (q : ℕ) : Filtration2 (M.Sub (Fin q)) :=
  shiftedJetFiltration (0 : M.F) q ⊞₂ jetFiltration2 c g hg hκ b radius8 θ q

end ZetaTheory.Probabilistic.JetComparison
