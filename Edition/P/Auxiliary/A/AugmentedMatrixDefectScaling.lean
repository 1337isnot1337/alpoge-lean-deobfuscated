/- Reading edition
Defines a defect using identity columns, proves its supermultiplicativity under Kronecker
products and uses iterated powers to bound it by a matrix value with scaled tag heights.
-/

module

public import P.Auxiliary.I.IdentityColumnInterpolationBound
public import P.Auxiliary.D.DiagonalUltrafilterLimitRelations
public import P.Auxiliary.P.PreorderedMatrixFunctionalWitness
import P.Auxiliary.C.ColumnSpanHeightsAndKroneckerSpans
import P.Auxiliary.U.UltralimitRealizationOfNorms

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

def identityColumnDefect {C : Type} (r : TaggedMatrixRank C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open UltralimitNorms in
theorem defect_mul_le_kronecker {C C' : Type} {r : TaggedMatrixRank C Unit} {r' : TaggedMatrixRank C' Unit} {r₂ : TaggedMatrixRank (C × C') Unit} {c₀ : C} {baseColRight : C'}
    (h₀ : r.one2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one2 ⟨(), 0⟩ ⟨baseColRight, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    identityColumnDefect r c₀ a v * identityColumnDefect r' baseColRight a' v' ≤ identityColumnDefect r₂ (c₀, baseColRight) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.nonempty_associated_structure
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨baseColRight, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [norm_const_one_eq_card_mul, h₀, mul_one]
  have hNormOneEqCard : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [norm_const_one_eq_card_mul, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : relHeight ω.M.toMeasuredSystem (.pow (ρ × ρ') (ω.K k)) (kroneckerIdentity ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [kroneckerIdentity, relHeight_columnSpan, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (kroneckerIdentity ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    rel_columnSpan_ne_top ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      relHeight ω.M.toMeasuredSystem (.pow (ρ × ρ') (ω.K k)) (kroneckerIdentity ω k a v a' v' ⊓ kroneckerIdentity ω k e 1 a' v') =
        identityColumnDefect r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [relHeight_inf_modular (T := kroneckerIdentity ω k a v a' v' ⊔ kroneckerIdentity ω k e 1 a' v') (by rw [kronecker_sup_left]; exact fin _ _ _ _)
      (pow_le_kronecker ..) (pow_le_kronecker ..) le_sup_left le_sup_right, kronecker_sup_left, len, len, len, he, identityColumnDefect]
    ring
  have four := relHeight_four_point (pow_le_kronecker ω k a v a' v') (pow_le_kronecker ω k a v e' 1) (pow_le_kronecker ω k e 1 a' v')
    (pow_le_kronecker ω k e 1 e' 1) (by rw [kronecker_sup_right, kronecker_sup_right, kronecker_sup_left]; exact fin _ _ _ _)
  rw [kronecker_sup_right, kronecker_sup_right, meet, meet, meet, hNormOneEqCard] at four
  have unit : kroneckerIdentity (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      span_bounded_elements_eq_top ω k (fun _ : ρ × ρ' => ⟨(c₀, baseColRight), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [kroneckerIdentity, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have hLenUnit := len e 1 e' 1
  rw [unit, relHeight_columnSpan, he, hNormOneEqCard] at hLenUnit
  rw [unit, kroneckerIdentity, relHeight_columnSpan_inf, hLenUnit] at four
  rw [identityColumnDefect.eq_1 r', identityColumnDefect.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.PositivelyHomogeneous) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem defect_pow_le_scaled_value_pow (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, Compatibility (𝒜 σ)}
    {c₀ : C} {r : TaggedMatrixRank C Unit}, UltralimitNorms.Setup2 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * identityColumnDefect r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, identityColumnDefect] using W.norm_height_scale_lower hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.exists_quotient_lift hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have hSquareMul := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at hSquareMul
    simp only [Tag.mul] at square
    rw [hSquareMul, NNReal.coe_mul, ← sq] at square
    have hMulPow := defect_mul_le_kronecker W.one_eq_exp W.one_eq_exp mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem defect_le_scaled_value {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, Compatibility (𝒜 σ)} {c₀ : C}
    {r : TaggedMatrixRank C Unit} (W : UltralimitNorms.Setup2 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    identityColumnDefect r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / identityColumnDefect r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact defect_pow_le_scaled_value_pow hF h0 h1 k W a v
end powers

theorem defect_bound_of_pairing_limit {F : Flat} (hF : F.PositivelyHomogeneous) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, Compatibility (𝒜 σ)} (hu : BoundedSupport (𝒱 : Filter S) u)
    (hb : BoundedPairing F (𝒱 : Filter S) u fun (_ : Unit) σ => Compatibility.basis2 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).IsBasis2) {r : TaggedMatrixRank C Unit}
    (hr : ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) 1 (scaledSeq u)
      (fun _ z => Compatibility.basis2 (𝒜 z.2)) r) (hc : ∀ c, r.ColumnDominatedBy c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : UltralimitNorms.Setup2 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := UltralimitNorms.norm_fromCols_height_bound r ⟨(), 0⟩ hc a v h0
    rw [W.norm_shift_height hF _ a v c, UltralimitNorms.norm_const_one_eq_card_mul, W.one_eq_exp] at h
    linarith
  ·
    have bound : identityColumnDefect r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (defect_le_scaled_value hF hl.1 hl.2 W _ v).trans_eq (W.norm_shift_height hF _ a v (l * c))
    rw [identityColumnDefect, W.norm_shift_height hF _ a v c] at bound
    linarith

end AuxiliaryTheory.PlanarValuation
