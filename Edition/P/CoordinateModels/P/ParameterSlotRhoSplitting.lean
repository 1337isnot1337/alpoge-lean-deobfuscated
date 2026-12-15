/- Reading edition
Introduces a difference of a power of the parameter variable and the last slot variable,
proves its exact weight and translation invariance, and splits products into vanishing and
tail-weight pieces.
-/

module
public import P.CoordinateModels.C.ControlledWittApproximation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def parameterSlot : CoordIndex (sevenSlotDepth (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def rho2 : CoordPolynomial K (sevenSlotDepth (m + 1)) := X (parameterSlot m) ^ p ^ m - X (lastSlotCoordinate (m + 1))

theorem pow_mul_coordWeight_parameter : ((p ^ m : ℕ) : ℝ) * coordWeight p (parameterSlot m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h4 : sevenSlotDepth (m + 1) 4 = m + 1 := by simp [sevenSlotDepth]
  rw [coordWeight, show (parameterSlot m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem coordWeight_lastSlot : coordWeight p (lastSlotCoordinate (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [coordWeight, show (lastSlotCoordinate (m + 1)).1 = (6, 0) from rfl, show sevenSlotDepth (m + 1) 6 = 1 by simp [sevenSlotDepth]]
  simp [hp]

theorem rho_mem_exactWeight_one {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6 : ω 6 = 1) : rho2 p K m ∈ exactWeight p _ K ω 1 := by
  have hu := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (parameterSlot m) (p ^ m)
  have ho := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (lastSlotCoordinate (m + 1)) 1
  rw [show (parameterSlot m).1.1 = 4 from rfl, h4, one_mul, pow_mul_coordWeight_parameter] at hu
  rw [show (lastSlotCoordinate (m + 1)).1.1 = 6 from rfl, h6, coordWeight_lastSlot, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem lastSlot_pow_mem_exactWeight {ω : Fin 7 → ℝ} (h6 : ω 6 = 1) (k : ℕ) :
    (X (lastSlotCoordinate (m + 1)) ^ k : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K ω k := by
  have h := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (lastSlotCoordinate (m + 1)) k
  rwa [show (lastSlotCoordinate (m + 1)).1.1 = 6 from rfl, h6, coordWeight_lastSlot, mul_one, mul_one] at h

theorem translateWitt_X_zeroDigit {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : CoordIndex dep) (h : w.1.2 = 0) :
    translateWitt dep K (integerWittPoint p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [translateWitt, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, CoordinateFamily.map, WittVector.map_coeff, integerWittPoint,
    ← WittVector.constantCoeff_apply, map_intCast, wittVariables, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem translate_witt_rho_eq_self [CharP K p] (z : Fin 3 → ℤ) : translateWitt _ K (integerWittPoint p K (sig v e z)) (rho2 p K m) = rho2 p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have hSigM : sig v e z (parameterSlot m).1.1 = z 1 := rfl
  have hSigSucc : sig v e z (lastSlotCoordinate (m + 1)).1.1 = z 1 := rfl
  rw [rho2, map_sub, map_pow, translateWitt_X_zeroDigit _ _ rfl, translateWitt_X_zeroDigit _ _ rfl, add_pow_char_pow, hSigM, hSigSucc,
    ← map_pow, hc]
  ring

theorem rho_pow_mem_translatedAbove [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho2 p K m ^ i ∈ translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 one2) θ := by
  have h : rho2 p K m ∈ exactWeight p _ K (indicatorWeight2 one2) 1 := rho_mem_exactWeight_one (by simp [indicatorWeight2, one2]) (by simp [indicatorWeight2, one2])
  rw [translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, translate_witt_rho_eq_self]
  exact mem_weightAbove_of_atLeast (mem_weightAtLeast_of_exact (weightedHomog_pow_mem h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : CoordPolynomial K (sevenSlotDepth (m + 1))}
    (hB : X (parameterSlot m) ^ (p ^ m * k) * B ∈ truncatedSpace p _ K N) :
    X (parameterSlot m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 one2) θ) ⊓ truncatedSpace p _ K N) ⊔
      (weightAbove p _ K (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ truncatedSpace p _ K (N - k) := by
    have h := mem_weightBelow_of_X_pow_mul hB
    have hu := pow_mul_coordWeight_parameter (p := p) (m := m)
    convert h using 2
    rw [show (parameterSlot m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (parameterSlot m) ^ (p ^ m) = rho2 p K m + X (lastSlotCoordinate (m + 1)) := by rw [rho2, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show rho2 p K m ^ i * X (lastSlotCoordinate (m + 1)) ^ (k - i) * (k.choose i : CoordPolynomial K (sevenSlotDepth (m + 1))) * B =
    k.choose i • (rho2 p K m ^ i * X (lastSlotCoordinate (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : rho2 p K m ^ i * X (lastSlotCoordinate (m + 1)) ^ (k - i) * B ∈ truncatedSpace p _ K N := by
    have h := mul_mem_weight_lt_of_le_lt (exactWeight_implies_upper_bound (weightedHomog_mul_mem (weightedHomog_pow_mem (rho_mem_exactWeight_one (ω := 1) h1 rfl) i)
      (lastSlot_pow_mem_exactWeight (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact mul_mem_vanishing_space (indicatorWeight_nonneg one2) (rho_pow_mem_translatedAbove v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := mul_mem_weightAbove (indicatorWeight_nonneg {6})
      (mem_weightAbove_of_atLeast (mem_weightAtLeast_of_exact (lastSlot_pow_mem_exactWeight (p := p) (K := K) (m := m) (by simp [indicatorWeight2]) (k - i))) hg)
      (rho2 p K m ^ i * B)
    rwa [show X (lastSlotCoordinate (m + 1)) ^ (k - i) * (rho2 p K m ^ i * B) =
      rho2 p K m ^ i * X (lastSlotCoordinate (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem embed_X_parameter : coordLevel K m v (X (parameterCoord m)) = X (parameterSlot m) := by
  rw [coordLevel, rename_X]
  rfl

theorem parameter_pow_dvd_embed {A : CoordPolynomial K (constantDepth 3 (m + 1))} {s : ℝ} (hA : A ∈ supportLowerBound p K m s) :
    X (parameterSlot m) ^ (p ^ m * ⌊s⌋₊) ∣ coordLevel K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (parameterCoord m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine exists_X_pow_mul_of_support_le fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (parameterCoord m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (parameterCoord m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [embed_X_parameter] using map_dvd (coordLevel K m v) hA'

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
