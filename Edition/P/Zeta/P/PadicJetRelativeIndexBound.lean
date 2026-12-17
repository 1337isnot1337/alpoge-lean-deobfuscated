/- Reading edition
Defines stacked images of jets under multiplication by powers of shifted cofactor
polynomials. The growth-rate term is at most the ℓ-adic relative index plus a local
defect term and an arbitrary positive error. Warning: `radius8` is the radius bound in
the hypothesis on the power, and `localDefect2` is the local defect weight.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.C.CofactorPowerRelativeIndex
public import P.Zeta.S.StackedJetRelativeIndexBound

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def jetPolyImage (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  SubmoduleModel.Sub.stack fun v => (A.placeImage ℓ (𝔟.jets (F.E.g v) b)).map (multMatrix (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem exists_rel_lower_bound_jet (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hFiniteDegree : 𝔟.HasFiniteDegree) {b i : ℕ} (hb : 1 ≤ b) (hBLeI : b ≤ i)
    (hi : i ≤ 2 * F.radius8) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.growthRate * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.placeImage ℓ (𝔟.b e)).map (F.taylorCoeffMatrix2 b e)) (F.jetPolyImage ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := CofactorRelative.exists_rel_stack_le F ℓ hFiniteDegree hb hBLeI hi hε
  refine ⟨e, ?_⟩
  have hU := CofactorRelative.rel_stack_map_cofactor_pow_eq F ℓ 𝔟 b i
  have hRelTriangle := MeasuredSystem.rel_triangle (A.pl ℓ).T.toMeasuredSystem
    (SubmoduleModel.Sub.stack fun v => A.placeImage ℓ (𝔟.jets (F.E.g v) b))
    ((A.placeImage ℓ (𝔟.b e)).map (F.taylorCoeffMatrix2 b e) ⊔ F.jetPolyImage ℓ 𝔟 b i) (F.jetPolyImage ℓ 𝔟 b i)
  rw [MeasuredSystem.rel_sup_left] at hRelTriangle
  unfold jetPolyImage at hRelTriangle ⊢
  rw [hU] at hRelTriangle
  set s : ℝ := ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hBLeIReal : (b : ℝ) ≤ i := by exact_mod_cast hBLeI
  have hBRealNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.growthRate 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.growthRate * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.growthRate * (i * b) * s = 𝔟.growthRate * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at hRelTriangle
    have h2 := hRelTriangle.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.growthRate * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end UniformNodeData

end ZetaTheory.Probabilistic
