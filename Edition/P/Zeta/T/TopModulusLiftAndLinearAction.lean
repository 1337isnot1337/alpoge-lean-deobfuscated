/- Reading edition
Unfolds low-order modular reduction, bounds the level exponent and carry ratio, lifts
nondegenerate families to the top modulus with small mismatch probability, and checks
equivariance under elementary matrix actions.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.R.ResidueRoundingApproximation
public import P.Zeta.J.JointLiftingToTopModulus
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.Zeta.G.GatheredPointLiftStability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SliceDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem low_digits_apply (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]

theorem level_le_ceil_Z_pow_five (E : ZeroDensityData2 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem dim_mul_pow_div_modulus_le (E : ZeroDensityData2 L) (hE : E.withinBounds 1) {m r q : ℕ} (hs : E.AdmissibleModulus m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTNonneg : (0 : ℝ) ≤ E.sc.T := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hW := E.width_params_exist.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hW.2.2.1
  have hBetaInvLe : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ hOneLeBetaT (by have := hE.1; omega)).trans hW.2.2.2.1
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast hFiveLeP
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have hLoNonneg : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have hBT4LeSq : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have hLoSqLe : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hLoSqLeUpsilon 2
    linarith
  have hBetaPos : 0 < E.g.β := by linarith
  have hCardLe : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have hCancel : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have hT4Le : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul hBetaInvLe hBT4LeSq (by positivity) (le_trans (by positivity) hBetaInvLe)
    have hT32LeT4 : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg hTNonneg (by linarith [E.sc.hundred_le_T] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ hOneLeT (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have hPowPos : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have hqPos : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos hPowPos (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ hqPos]
  have hTauNonneg : 0 ≤ E.sc.τ := le_trans (by positivity) hBetaInvLe
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem lift_top3 : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AdmissibleModulus m r (q i)) → E.jointlyNondegenerate X →
      ∃ coords3 : ι → SampleDomain → ResidueVector E.w.D E.top, E.jointlyNondegenerate coords3 ∧
        ∀ i, prob (fun o => E.upper_companion r (coords3 i) o ≠ E.upper_companion r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have hRLe17 := level_le_ceil_Z_pow_five E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : Uniform2 (fun o i => X i o) := hX
  obtain ⟨Ê, hEhatGood, hEhatBound⟩ := ResidueRounding.exists_balanced_approximants (E.P ^ r) q X hk hX'
  have hEhatNondeg : Uniform2 (fun ω => ((fun i => Ê i ω), ())) :=
    Locality.nondegenerate_comp_equiv hEhatGood (Equiv.prodPUnit (ι → ResidueVector E.w.D (E.P ^ r))).symm
  obtain ⟨coords3, hXs, hres⟩ := TopModulusLifting.exists_nondegenerate_family_lift E r hRLe17 Ê (fun _ => ()) hEhatNondeg
  refine ⟨coords3, Locality.nondegenerate_fst_of_pair hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.upper_companion r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (low_digits_apply E r (X i) o)
  simp only [h1]
  exact (hEhatBound i).trans (dim_mul_pow_div_modulus_le E hE (hs i))

theorem linear_comb_nondegenerate_and_reduce (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (coords3 : Option μ → SampleDomain → ResidueVector E.w.D E.top) (hG : G = 1 ∨ G = augmentedMatrix6 μ) (hX : E.jointlyNondegenerate coords3) :
    E.jointlyNondegenerate (fun i ω => ∑ j, G i j • coords3 j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.upper_companion r (fun ω => ∑ j, G i j • coords3 j ω) = E.matrixCombine G r coords3 i := by
  classical
  let F : (Option μ → ResidueVector E.w.D E.top) →+ (Option μ → ResidueVector E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, ZeroDensityData2.augmentedMatrix6, Fintype.sum_option]
      | some k => simp [F, ZeroDensityData2.augmentedMatrix6, Fintype.sum_option, ite_smul]
  have hX' : Uniform2 (fun o i => coords3 i o) := hX
  refine ⟨Uniform2.comp hX' (uniform_fibers_surjective_add_hom F hF), fun r hr i => ?_⟩
  have hRLe17 := level_le_ceil_Z_pow_five E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hRLe17
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : SampleDomain → ResidueVector E.w.D E.top) (o : SampleDomain) (j : E.w.D), E.upper_companion r Y o j = g (Y o j) := by
    intro Y o j
    show E.upper_companion r Y o j = ZMod.cast (Y o j)
    rw [low_digits_apply, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, ZeroDensityData2.matrixCombine, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end ZetaTheory.ZeroDensityData2.SliceDecomposition

end
