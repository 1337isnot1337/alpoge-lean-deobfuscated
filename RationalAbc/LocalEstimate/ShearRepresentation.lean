import RationalAbc.LocalEstimate.FlagTriangular
import RationalAbc.LocalEstimate.ShearPresentation
import RationalAbc.LocalEstimate.SignedShears

/-!
# Building an action from two shears

At parameter one the two shears send opposite flags to the same
third flag. Diagonal scaling gives lower(s)·high = upper(s⁻¹)·low
for s ≠ 0. For t ≠ 0 the Weyl word exchanges the two flags and
permutes their weight spaces. To prove the conjugation identity
on operators, form the quotient of the two candidate operators.
It is block-unitriangular in one direction and fixes the opposite
flag, so it is the identity.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open GapFrame GapFrame.Presentation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M41085 · lines 22–28, the two signed shear laws, with the join
-- from P.M40034 line 113, on a fixed integer resolution.
structure ShearPair (P : IntegerResolution M) where
  down : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  up : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  u : K → M.toSubmoduleModel.endomorphismAlgebra
  v : K → M.toSubmoduleModel.endomorphismAlgebra
  lowerShear : SignedShear P 1 down u
  upperShear : SignedShear P (-1) up v
  join : ∀ i, (P.atLeast i).mapEnd (u 1) = (P.below (-i)).mapEnd (v 1)

namespace ShearPair
variable {P : IntegerResolution M} (S : ShearPair P)

-- Project 11 · P.M40034 · lines 88–128
def lowerUnit (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.lowerShear.unit α
def upperUnit (β : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.upperShear.unit β

theorem lower_add (α β : K) : S.lowerUnit (α + β) = S.lowerUnit α * S.lowerUnit β := S.lowerShear.unit_add α β
theorem upper_add (α β : K) : S.upperUnit (α + β) = S.upperUnit α * S.upperUnit β := S.upperShear.unit_add α β

theorem scale_lower (α : K) (t : Kˣ) : S.lowerUnit (α * t) = (P.weightUnit id t)⁻¹ * S.lowerUnit α * P.weightUnit id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.lowerShear.diagonal_commute (fun i l => by simp [zpow_add₀]) α)

theorem scale_upper (β : K) (t : Kˣ) : S.upperUnit (β * (t : K)⁻¹) = (P.weightUnit id t)⁻¹ * S.upperUnit β * P.weightUnit id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.upperShear.diagonal_commute (fun i l => by simp [zpow_add₀]) β)

theorem raises (β : K) : P.RaisesUnipotently (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.upperShear.diagonal_block, P.idem]
  · rw [S.upperShear.off β a b (by omega), P.orthogonal a b hlt.ne]

theorem lower_fixes_low (α : K) : S.lowerUnit α • P.lowFlag = P.lowFlag :=
  WeightFlag.fixed fun _ => P.stabilizes_below_of_blocks (fun a b h => S.lowerShear.off α a b (by omega)) _

theorem upper_fixes_high (β : K) : S.upperUnit β • P.highFlag = P.highFlag := WeightFlag.fixed (S.raises β).stable

theorem joins {s : K} (hs : s ≠ 0) : S.lowerUnit s • P.highFlag = S.upperUnit s⁻¹ • P.lowFlag := by
  have join : S.lowerUnit 1 • P.highFlag = S.upperUnit 1 • P.lowFlag := funext S.join
  have hu := S.scale_lower 1 (Units.mk0 s hs)
  have hv := S.scale_upper 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hv
  rw [hu, hv, mul_smul, mul_smul, mul_smul, mul_smul, IntegerResolution.fixes_highFlag, IntegerResolution.fixes_lowFlag, join]

theorem joins_inv {s : K} (hs : s ≠ 0) : S.upperUnit s • P.lowFlag = S.lowerUnit s⁻¹ • P.highFlag := by
  rw [S.joins (inv_ne_zero hs), inv_inv]

theorem lower_combine (α β : K) (w : WeightFlag M) : S.lowerUnit α • S.lowerUnit β • w = S.lowerUnit (α + β) • w := by rw [lower_add, mul_smul]

theorem upper_combine (α β : K) (w : WeightFlag M) : S.upperUnit α • S.upperUnit β • w = S.upperUnit (α + β) • w := by rw [upper_add, mul_smul]

theorem lower_trivial (w : WeightFlag M) : S.lowerUnit 0 • w = w := by rw [lowerUnit, S.lowerShear.unit_zero, one_smul]

theorem upper_trivial (w : WeightFlag M) : S.upperUnit 0 • w = w := by rw [upperUnit, S.upperShear.unit_zero, one_smul]

-- Project 11 · P.M40034 · lines 130–169
theorem weyl_action (t : K) (w : WeightFlag M) : weyl S.lowerUnit S.upperUnit t • w = S.lowerUnit t • S.upperUnit (-t⁻¹) • S.lowerUnit t • w := by
  rw [weyl, mul_smul, mul_smul]

theorem weyl_high {t : K} (ht : t ≠ 0) : weyl S.lowerUnit S.upperUnit t • P.highFlag = P.lowFlag := by
  rw [weyl_action, S.joins ht, upper_combine, neg_add_cancel, upper_trivial, lower_fixes_low]

theorem weyl_low {t : K} (ht : t ≠ 0) : weyl S.lowerUnit S.upperUnit t • P.lowFlag = P.highFlag := by
  rw [weyl_action, lower_fixes_low, S.joins_inv (neg_ne_zero.2 (inv_ne_zero ht)), lower_combine, inv_neg, inv_inv,
    add_neg_cancel, lower_trivial]

theorem weyl_direction {t : K} (ht : t ≠ 0) (a : K) :
    weyl S.lowerUnit S.upperUnit t • S.lowerUnit a • P.highFlag = S.upperUnit (-a / t ^ 2) • P.lowFlag := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [lower_trivial, S.weyl_high ht, neg_zero, zero_div, upper_trivial]
  rw [weyl_action, lower_combine]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, lower_trivial, upper_fixes_high, S.joins ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.joins h₀, upper_combine, e, S.joins_inv (by simp [*]), lower_combine, S.joins_inv (by simp [*])]
    congr 2
    field_simp
    ring

theorem weyl_ratio (t : Kˣ) :
    weyl S.lowerUnit S.upperUnit t * (weyl S.lowerUnit S.upperUnit 1)⁻¹ = P.weightUnit (fun i => -2 * i - 1) t := by
  have conj : weyl S.lowerUnit S.upperUnit t = (P.weightUnit id t)⁻¹ * weyl S.lowerUnit S.upperUnit 1 * P.weightUnit id t := by
    have hu := S.scale_lower 1 t
    have hv := S.scale_upper (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hv
    rw [weyl, weyl, hu, hv, inv_one]
    group
  rw [conj, mul_assoc _ (weyl _ _ _), IntegerResolution.swaps_weightUnit (S.weyl_high one_ne_zero) (S.weyl_low one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← IntegerResolution.weightUnit_add]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

-- Project 11 · P.M40034 · lines 171–207
theorem raises_conjugate {n : M.toSubmoduleModel.endomorphismAlgebraˣ} (h₀ : n • P.highFlag = P.lowFlag) (h₁ : n • P.lowFlag = P.highFlag)
    (a : K) : P.RaisesUnipotently (n * S.lowerUnit a * n⁻¹).1 := by
  have conj : ∀ i, P.π i = n.1 * P.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [IntegerResolution.swaps_projection h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have block : P.π (-i - 1) * S.u a * P.π (-j - 1) = P.π (-i - 1) * P.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.lowerShear.diagonal_block, P.idem]
    · rw [S.lowerShear.off a _ _ (by omega), P.orthogonal _ _ (by omega)]
  calc P.π i * (n * S.lowerUnit a * n⁻¹).1 * P.π j = n.1 * (P.π (-i - 1) * S.u a * P.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = P.π i * P.π j := by
        rw [block, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem weyl_lower {t : K} (ht : t ≠ 0) (a : K) :
    weyl S.lowerUnit S.upperUnit t * S.lowerUnit a = S.upperUnit (-a / t ^ 2) * weyl S.lowerUnit S.upperUnit t := by
  set n := weyl S.lowerUnit S.upperUnit t
  have h₀ : n • P.highFlag = P.lowFlag := S.weyl_high ht
  have fix : ((S.upperUnit (-a / t ^ 2))⁻¹ * (n * S.lowerUnit a * n⁻¹)) • P.lowFlag = P.lowFlag := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.weyl_direction ht, inv_smul_smul]
  have one : (S.upperUnit (-a / t ^ 2))⁻¹ * (n * S.lowerUnit a * n⁻¹) = 1 := by
    refine Units.ext (IntegerResolution.RaisesUnipotently.eq_one ((S.raises (-(-a / t ^ 2))).mul (S.raises_conjugate h₀ (S.weyl_low ht) a)) fun i => ?_)
    simpa only [Stabilizes, WeightFlag.smul_apply, IntegerResolution.lowFlag, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem weyl_upper {t : K} (ht : t ≠ 0) (b : K) :
    weyl S.lowerUnit S.upperUnit t * S.upperUnit b = S.lowerUnit (-(t ^ 2 * b)) * weyl S.lowerUnit S.upperUnit t := by
  have inv : weyl S.lowerUnit S.upperUnit (-t) = (weyl S.lowerUnit S.upperUnit t)⁻¹ := by
    simp only [weyl, lowerUnit, upperUnit, inv_neg, SignedShear.unit_neg]
    group
  have h := S.weyl_lower (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

-- Project 11 · P.M40034 · lines 209–217
theorem representation : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ, (∀ α, ρ (lower α) = S.lowerUnit α) ∧
    (∀ β, ρ (upper β) = S.upperUnit β) ∧ ∀ t : Kˣ, ρ (torus t) = P.weightUnit (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hv⟩ := exists_representation S.lowerUnit S.upperUnit S.lower_add S.upper_add (fun _ => S.weyl_lower) (fun _ => S.weyl_upper)
    fun s hs t ht => by
      have h := P.weightUnit_mul (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.weyl_ratio, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hv, fun t => ?_⟩
  rw [← S.weyl_ratio, ← Presentation.weyl_torus]
  simp only [weyl, map_mul, map_inv, hu, hv]

/-- Package the representation in the interface used for weight transfer. -/
theorem action : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ,
    Nonempty (WeightAction P ρ) ∧ ∀ α, (ρ (lower α)).1 = S.u α := by
  obtain ⟨ρ, hu, hv, ht⟩ := S.representation
  refine ⟨ρ, ⟨⟨S.down, S.up, ?_, ?_, ?_, ?_, ?_⟩⟩, fun α => congrArg Units.val (hu α)⟩
  · intro α i l
    rw [hu]
    simpa only [one_mul, lowerUnit, SignedShear.unit] using S.lowerShear.block α i l
  · intro α i j h
    rw [hu]
    exact S.lowerShear.off α i j (by omega)
  · intro β i l
    rw [hv]
    simpa only [neg_one_mul, add_neg_cancel_right, upperUnit, SignedShear.unit] using S.upperShear.block β (i + l) l
  · intro β i j h
    rw [hv]
    exact S.upperShear.off β i j (by omega)
  · intro t
    rw [ht, P.weightUnit_val]

end ShearPair
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
