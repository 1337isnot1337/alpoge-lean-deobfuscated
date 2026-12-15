/- Reading edition
Defines integer weights on symplectic indices and the diagonal torus they generate. It
proves conjugation by this torus is multiplicative, compatible with complexification, and
rescales graph matrices and period points.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.SymplecticReduction
open Matrix Complex PureShimura2 MixedShimura3
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphInclusion)
open MixedShimura2 (e3 low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : SymplecticIndex (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem eta_castAdd (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem eta_natAdd (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem omega_inl2 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem omega_inr (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem omega_inl (i : SymplecticIndex g) : ω g r (e3 g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [eta_castAdd i, neg_eq_zero.2 (eta_castAdd i)]
theorem omega_inr_inl (j : Fin r) : ω g r (e3 g r (.inr (.inl j))) = 1 := eta_natAdd j
theorem omega_inr_inr (j : Fin r) : ω g r (e3 g r (.inr (.inr j))) = -1 := congrArg Neg.neg (eta_natAdd j)
theorem neg_grading_eq_diagonal : -MixedShimura2.lowerRightBlock2 g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (e3 g r).surjective a
  obtain ⟨b, rfl⟩ := (e3 g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [MixedShimura2.lowerRightBlock2, MixedShimura2.toSubmodule2, MixedShimura2.matrixBlock, omega_inl, omega_inr_inl, omega_inr_inr, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def logHeight2 (t : K) : MatrixFamily (g + r) K := diagonal fun a => t ^ ω g r a
theorem torus_mul_eq_one (h : s * t = 1) : (logHeight2 s : MatrixFamily (g + r) K) * logHeight2 t = 1 := by
  simp only [logHeight2, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def powAct (t : K) : MatrixFamily (g + r) K →ₗ[K] MatrixFamily (g + r) K := LinearMap.mulLeftRight K (logHeight2 t, logHeight2 t⁻¹)
theorem powAct_eq_conj2 (A : MatrixFamily (g + r) K) : powAct t A = logHeight2 t * A * logHeight2 t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem hIndexJ : (logHeight2 t : MatrixFamily (g + r) K) * J _ K = J _ K * logHeight2 t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [logHeight2, J, omega_inl2, omega_inr, one_apply, e]
theorem hLow4 (j : Fin r) : logHeight2 t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [logHeight2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, omega_inl2, eta_natAdd, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem powAct_apply2 (A : MatrixFamily (g + r) K) (a b) : powAct t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [powAct_eq_conj2, logHeight2, logHeight2, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem powAct_mul3 (A C : MatrixFamily (g + r) K) : powAct t (A * C) = powAct t A * powAct t C := by
  simp only [powAct_eq_conj2, mul_assoc]
  rw [← mul_assoc (logHeight2 t⁻¹) (logHeight2 t), torus_mul_eq_one (inv_mul_cancel₀ h), one_mul]
theorem powAct_inv_powAct (A : MatrixFamily (g + r) K) : powAct t⁻¹ (powAct t A) = A := Matrix.ext fun a b => by
  rw [powAct_apply2 (inv_ne_zero h), powAct_apply2 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem powAct_preserves {t : ℚ} (h : t ≠ 0) {A : MatrixFamily (g + r) ℚ} (p : MixedShimura2.IsParabolicInfinitesimal A) : MixedShimura2.IsParabolicInfinitesimal (powAct t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (logHeight2 s : MatrixFamily (g + r) ℚ)ᵀ = logHeight2 s := fun s => diagonal_transpose _
    have v := hIndexJ (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => logHeight2 t⁻¹ * X * logHeight2 t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [IsInfinitesimallySymplectic, powAct_eq_conj2, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, hIndexJ, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [powAct_eq_conj2, ← mulVec_mulVec, ← mulVec_mulVec, hLow4, mulVec_smul, b, mulVec_smul, mulVec_smul, hLow4, smul_comm c, inv_smul_smul₀ h]
theorem conj_toC {t : ℚ} (h : t ≠ 0) (A : MatrixFamily (g + r) ℚ) : MixedShimura2.toC (powAct t A) = powAct (t : ℂ) (MixedShimura2.toC A) := Matrix.ext fun a b => by
  rw [powAct_apply2 (Rat.cast_ne_zero.2 h), MixedShimura2.toC, MixedShimura2.toC, map_apply, map_apply, powAct_apply2 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : CoordinateFamily (g + r)}
def weightScale2 (t : ℂ) (T : CoordinateFamily (g + r)) : CoordinateFamily (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem rescale_rescale (h : s * t = 1) : weightScale2 s (weightScale2 t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [weightScale2, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem weightScale_mem_gridContraction (m : T ∈ MixedShimura2.siegelBlockMatrices g r) : weightScale2 t T ∈ MixedShimura2.siegelBlockMatrices g r := ⟨Matrix.ext fun i j => by
  simp only [weightScale2, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (weightScale2 t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [weightScale2, eta_castAdd]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem logDeriv2 (a j) : periodGraphInclusion (weightScale2 t T) a j = t ^ ω g r a * periodGraphInclusion T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [periodGraphInclusion, omega_inr, one_apply, e, zpow_ne_zero _ h]
theorem graph_rescale_eq_conj (u : star t = t) : MixedShimura2.inducedMap (weightScale2 t T) = powAct t (MixedShimura2.inducedMap T) := by
  have f : MixedShimura2.left_supplement_of_base (weightScale2 t T) = logHeight2 t * MixedShimura2.left_supplement_of_base T * logHeight2 t := by
    ext a (j | j)
    · rw [logHeight2, mul_diagonal, diagonal_mul]
      exact logDeriv2 h a j
    · rw [logHeight2, mul_diagonal, diagonal_mul, omega_inr]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [MixedShimura2.left_supplement_of_base, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [logDeriv2 h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, eta_castAdd, neg_zero]
      · have := congrFun (hLow4 (g := g) (t := t) j) a
        rw [logHeight2, mulVec_diagonal] at this
        simp only [MixedShimura2.left_supplement_of_base, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, eta_natAdd, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (logHeight2 t : MatrixFamily (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * logHeight2 t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [logHeight2, one_apply, e, mul_comm]
  have i := torus_mul_eq_one (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [MixedShimura2.inducedMap, MixedShimura2.inducedMap, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, powAct_eq_conj2, mul_assoc _ (logHeight2 t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (logHeight2 t) (logHeight2 t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem powAct_apply_of_mem_graded {k : ℕ} {x : Vec2 n ℚ} (m : x ∈ inducedMap D.L D.w ℚ k) : powAct t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.monoElt D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, neg_grading_eq_diagonal] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [powAct_apply2 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def rescaledEmbedding (i : t⁻¹.den = 1) : CoordinateRankEmbedding D μ₀ r B 𝔲 where
  ρ := powAct t ∘ₗ e.ρ
  α := e.α
  σ μ := (weightScale2 t (e.σ μ).1, (e.σ μ).2)
  hyPolar := ⟨e.hyPolar.1, fun A => (e.hyPolar.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((powAct_apply_of_mem_graded e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (powAct_apply_of_mem_graded e h (D.low m))⟩⟩⟩
  monoElt x := ⟨powAct_preserves h (e.monoElt x).1, (e.monoElt x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.monoElt x).2.2, map_sub, powAct_mul3 h, powAct_mul3 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← powAct_inv_powAct h (e.ρ x), show powAct t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, neg_grading_eq_diagonal]
    ext a b
    rw [powAct_apply2 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : powAct (t : ℂ) ((2 * I) • ∑ i, μ i • MixedShimura2.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • MixedShimura2.toC ((powAct t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, conj_toC h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨weightScale_mem_gridContraction a.1, a.2⟩, b, (graph_rescale_eq_conj h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (weightScale2 (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨weightScale_mem_gridContraction a.1, a.2⟩, b,
        (graph_rescale_eq_conj (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, powAct_inv_powAct h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (rescale_rescale (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := SymplecticIndex g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, powAct_apply2 h, omega_inl, omega_inr_inr, Finset.mul_sum]
    simp
  localShiftPoint s m p j := by
    have := e.localShiftPoint (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => powAct_apply_of_mem_graded e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end ShimuraComponentBounds.Q.SymplecticReduction
