/- Reading edition
Bounds endomorphism orders of an extended filtration datum by a multiple of an error term,
using agreement of the extension data with the original on old indices and norm bounds.
-/

module

public import P.AuxiliaryBounds.E.EndomorphismOrderUpperBound
public import P.ZeroEstimates.S.SupportExtensionAndDegreeBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem endomorphismOrders_le_of_extension {k : ℕ} (hk : 1 ≤ k) (D : LocalModels.Data2 A.M k) (nextData : LocalModels.Data2 A.M (k + 1)) (childData : ZMod P → LocalModels.Data2 A.M (k + 1))
    (hgi : ∀ w : Fin k, nextData.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, nextData.z w.castSucc = D.z w)
    (hRCastSucc : ∀ w : Fin k, nextData.R w.castSucc = D.R w)
    (hFamilyGCastSucc : ∀ v (w : Fin k), (childData v).g w.castSucc = D.g w) (hzPrefix : ∀ v (w : Fin k), (childData v).z w.castSucc = D.z w)
    (hRPrefix : ∀ v (w : Fin k), (childData v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (hThetaLeOne : θ ≤ 1)
    (hRatioLe10 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ gramArg F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.restrictValue P T₀ ⊞₂ A.restrictValue P gramArg = 0)
    (hF : ∀ v, A.restrictValue P F₁ ⊞₂ A.restrictValue P (F₂ v) = A.restrictValue P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : IsIntegerStep y R) (hx : ∀ v, IsIntegerStep (x v) R)
    (hgLast2 : nextData.g (Fin.last k) = chartMatrix OnePoint.infty) (hzLast : nextData.z (Fin.last k) = y)
    (hRLast2 : nextData.R (Fin.last k) = R)
    (hgl : ∀ v, (childData v).g (Fin.last k) = shear6 (u v)) (hzLastFamily : ∀ v, (childData v).z (Fin.last k) = x v)
    (hRLastFamily : ∀ v, (childData v).R (Fin.last k) = R)
    {δ : ℝ} (hyDist : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {normSqBound D₁ m₁ m₂ err : ℝ} (hErrNonneg11 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * norm2 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * normSqBound + err)
    (hh : (k : ℝ) ^ 2 * normSqBound - 2 * k * D₁ - err ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ norm2 (nextData.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2)
    (hWitness : ∀ v, 2 * k * lo * m₂ - err ≤ norm2 ((childData v).supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, pairing2 (D.z w) gramArg)
    (hyNormSq : norm2 y ^ 2 ≤ err) (hxn : ∀ v, norm2 (x v) ^ 2 ≤ err) (hδ : δ * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ err)
    (v : ZMod P) :
    filtrationDefect P D.supportFiltration v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hLoPos : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hHiPos : (0 : ℝ) < hi := lt_of_lt_of_le hLoPos (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hKSqPos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := norm2 (D.supportFiltration.eval2 (0, 1)) with hrDef
  have hSumNonneg : 0 ≤ normSqBound + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * normSqBound + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := div_nonneg this hKSqPos.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := this
      _ = normSqBound + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, norm2 (D.z w) ≤ Real.sqrt (normSqBound + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : norm2 (D.z w) ^ 2 ≤ normSqBound + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc norm2 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * norm2 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := by gcongr
        _ = normSqBound + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (MetricCone.normOf_nonneg _)] at h3
  have hKey := support_degree_le_norm_sq_sub_fiber D hζ hp
  rw [Real.sq_sqrt hSumNonneg] at hKey
  have hBound : D.supportFiltration.degree4 ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (normSqBound + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * normSqBound + err := by field_simp
    rw [this] at hKey
    nlinarith [hh]
  have hci := generic_fiber_norm_sq_increment_le D nextData hgi hzi hRCastSucc hp
  rw [hgLast2, hzLast, hRLast2] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - D.supportFiltration.degree4 := by
    nlinarith [hci, hinf, hyNormSq, hBound]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.supportFiltration.truncatedLocalPairing (shear6 (u w)) (x w) R := by
    intro w
    have hMain := generic_fiber_norm_sq_increment_le D (childData w) (hFamilyGCastSucc w) (hzPrefix w) (hRPrefix w) hp
    rw [hgl w, hzLastFamily w, hRLastFamily w] at hMain
    nlinarith [hMain, hWitness w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, pairing2 (D.z w) gramArg := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ hHiPos]
    linarith [hb]
  have key := endomorphismOrders_le_of_reductions P D hlo hlh hθ hThetaLeOne hRatioLe10 F₂ u hu hT hF hq x hy hx hyDist hxd h₁ h₂ hb' le_rfl v
  have hNonneg : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hErrNonneg11]
  calc filtrationDefect P D.supportFiltration v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ hNonneg
      exact max_le ho (by positivity)

end ZeroEstimates
