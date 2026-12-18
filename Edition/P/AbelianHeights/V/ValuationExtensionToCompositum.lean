/- Reading edition
In an algebraic extension, some power of the value of each nonzero element comes
from the base. Equivalent real valuations that agree on the base therefore agree
upstairs. Use a joint valuation ring to extend both valuations to a compositum.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.C.CompositumValuationStatements
public import P.AbelianHeights.J.JointValuationRingFromSmallSums
public import P.AbelianHeights.S.SmallProductSumsAreNotOne

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.ValuationExtension9
open scoped NNReal

private lemma val_pow_diff_eq_base_ratio {E F Γ₀ : Type*} [Field E] [Field F] [Algebra E F] [LinearOrderedCommGroupWithZero Γ₀]
    (ν : Valuation F Γ₀) {x : F} {a b : E} {i j : ℕ} (hij : i < j)
    (h : ν (algebraMap E F a * x ^ i) = ν (algebraMap E F b * x ^ j)) (h0 : ν (algebraMap E F a * x ^ i) ≠ 0) :
    ν (x ^ (j - i)) = ν (algebraMap E F (a / b)) := by
  have hb : ν (algebraMap E F b) ≠ 0 := by
    intro hb
    rw [map_mul ν (algebraMap E F b), hb, zero_mul] at h
    exact h0 h
  have hxi : ν (x ^ i) ≠ 0 := by
    intro hx
    rw [map_mul, hx, mul_zero] at h0
    exact h0 rfl
  rw [map_div₀ (algebraMap E F), map_div₀ ν]
  refine (eq_div_iff hb).2 (mul_right_cancel₀ hxi ?_)
  calc ν (x ^ (j - i)) * ν (algebraMap E F b) * ν (x ^ i)
      = ν (algebraMap E F b) * (ν (x ^ (j - i)) * ν (x ^ i)) := by rw [mul_right_comm, mul_comm]
    _ = ν (algebraMap E F b * x ^ j) := by rw [← pow_sub_mul_pow x hij.le, map_mul, map_mul]
    _ = ν (algebraMap E F a) * ν (x ^ i) := by rw [← h, map_mul]

theorem exists_pow_val_in_base {E F Γ₀ : Type*} [Field E] [Field F] [Algebra E F]
    [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation F Γ₀) {x : F} (hx : IsAlgebraic E x) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : E, ν (x ^ n) = ν (algebraMap E F e) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, one_pos, 0, by simp⟩
  have hint : IsIntegral E x := hx.isIntegral
  set p := minpoly E x with hp
  have hMonic : p.Monic := minpoly.monic hint
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hint
  let f : ℕ → F := fun i => algebraMap E F (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), f i = 0 := by
    have := minpoly.aeval E x
    rw [← hp, Polynomial.aeval_eq_sum_range] at this
    simpa [f, Algebra.smul_def] using this
  obtain ⟨i, hi, hMax⟩ := Finset.exists_max_image (Finset.range (p.natDegree + 1)) (fun i => ν (f i))
    ⟨p.natDegree, by simp⟩
  have hfd : ν (f p.natDegree) ≠ 0 := by
    simp [f, hMonic.coeff_natDegree, hx0]
  have hfi : ν (f i) ≠ 0 := fun h => hfd (le_antisymm (h ▸ hMax _ (by simp)) zero_le')
  obtain ⟨j, hj, hji, hle⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ i ∧ ν (f i) ≤ ν (f j) := by
    by_contra hcon
    push_neg at hcon
    have := Valuation.map_sum_eq_of_lt ν hi fun j hj =>
      hcon j (Finset.mem_sdiff.1 hj).1 (by simpa using (Finset.mem_sdiff.1 hj).2)
    rw [hsum, map_zero] at this
    exact hfi this.symm
  have heq : ν (f i) = ν (f j) := le_antisymm hle (hMax j hj)
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt, _, val_pow_diff_eq_base_ratio ν hlt heq.symm (heq ▸ hfi)⟩
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt, _, val_pow_diff_eq_base_ratio ν hlt heq hfi⟩

theorem valuation_eq_of_equiv_agree_base {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {v₁ v₂ : Valuation L ℝ≥0} (h : v₁.IsEquiv v₂)
    (hK : ∀ k, v₁ (algebraMap K L k) = v₂ (algebraMap K L k)) : v₁ = v₂ := by
  refine Valuation.ext fun x => ?_
  obtain ⟨n, hn, e, he⟩ := exists_pow_val_in_base (E := K) v₁ (Algebra.IsAlgebraic.isAlgebraic x)
  have hValPow : v₂ (x ^ n) = v₂ (algebraMap K L e) :=
    le_antisymm (h.le_iff_le.1 he.le) (h.le_iff_le.1 he.ge)
  have : v₁ x ^ n = v₂ x ^ n := by rw [← map_pow, ← map_pow, he, hValPow, hK]
  exact (pow_left_inj₀ zero_le zero_le hn.ne').1 this

theorem valuation_extension_exists : valuationRingHasValuation := by
  intro E F _ _ _ _ w O hO
  classical
  set ν := O.valuation with hν
  have hequiv : (ν.comap (algebraMap E F)).IsEquiv w := by
    refine Valuation.isEquiv_iff_val_le_one.2 fun {x} => ?_
    rw [Valuation.comap_apply, hν, O.valuation_le_one_iff]
    exact hO x
  have hle : ∀ a b : E, ν (algebraMap E F a) ≤ ν (algebraMap E F b) ↔ w a ≤ w b := fun a b =>
    hequiv.le_iff_le
  have hPowVal : ∀ x : F, ∃ n : ℕ, 0 < n ∧ ∃ e : E, ν (x ^ n) = ν (algebraMap E F e) := fun x =>
    exists_pow_val_in_base ν (Algebra.IsAlgebraic.isAlgebraic x)
  choose n hn e he using hPowVal
  have hPowEq : ∀ x, ν x ^ n x = ν (algebraMap E F (e x)) := fun x => by rw [← map_pow]; exact he x
  let f : F → ℝ≥0 := fun x => w (e x) ^ ((n x : ℝ)⁻¹)
  have hFPow : ∀ x, f x ^ n x = w (e x) := fun x => NNReal.rpow_inv_natCast_pow _ (hn x).ne'
  have key : ∀ x (m : ℕ) (d : E), 0 < m → ν (x ^ m) = ν (algebraMap E F d) → f x ^ m = w d := by
    intro x m d hm hd
    have h1 : ν (algebraMap E F (e x ^ m)) = ν (algebraMap E F (d ^ n x)) := by
      have hd' := hd
      simp only [map_pow] at hd' ⊢
      rw [← hPowEq, ← hd', ← pow_mul, ← pow_mul, mul_comm]
    have h2 : w (e x ^ m) = w (d ^ n x) := le_antisymm ((hle _ _).1 h1.le) ((hle _ _).1 h1.ge)
    refine (pow_left_inj₀ zero_le zero_le (hn x).ne').1 ?_
    rw [← pow_mul, mul_comm, pow_mul, hFPow, ← map_pow, h2, map_pow]
  have common : ∀ x y : F, ∃ N : ℕ, 0 < N ∧ ∃ a b : E,
      ν (x ^ N) = ν (algebraMap E F a) ∧ ν (y ^ N) = ν (algebraMap E F b) := by
    intro x y
    refine ⟨n x * n y, Nat.mul_pos (hn x) (hn y), e x ^ n y, e y ^ n x, ?_, ?_⟩
    · simp only [pow_mul, map_pow, hPowEq]
    · simp only [pow_mul', map_pow, hPowEq]
  have mono : ∀ x y, ν x ≤ ν y → f x ≤ f y := by
    intro x y hxy
    obtain ⟨N, hN, a, b, ha, hb⟩ := common x y
    have h1 : w a ≤ w b := (hle a b).1 (by rw [← ha, ← hb, map_pow, map_pow]; exact pow_le_pow_left' hxy N)
    refine (pow_le_pow_iff_left₀ zero_le zero_le hN.ne').1 ?_
    rw [key x N a hN ha, key y N b hN hb]
    exact h1
  have hFZero : f 0 = 0 := by simpa using key 0 1 0 one_pos (by simp)
  have f1 : f 1 = 1 := by simpa using key 1 1 1 one_pos (by simp)
  let v : Valuation F ℝ≥0 :=
    { toFun := f
      map_zero' := hFZero
      map_one' := f1
      map_mul' := fun x y => by
        obtain ⟨N, hN, a, b, ha, hb⟩ := common x y
        have hab : ν ((x * y) ^ N) = ν (algebraMap E F (a * b)) := by
          rw [mul_pow, map_mul, ha, hb, map_mul, map_mul]
        refine (pow_left_inj₀ zero_le zero_le hN.ne').1 ?_
        rw [mul_pow, key _ N _ hN hab, key x N a hN ha, key y N b hN hb, map_mul]
      map_add_le_max' := fun x y => by
        rcases le_total (ν x) (ν y) with h | h
        · exact (mono _ _ ((ν.map_add x y).trans (max_eq_right h).le)).trans (le_max_right _ _)
        · exact (mono _ _ ((ν.map_add x y).trans (max_eq_left h).le)).trans (le_max_left _ _) }
  refine ⟨v, fun x => ?_, fun x => ?_⟩
  · show f (algebraMap E F x) = w x
    simpa using key (algebraMap E F x) 1 x one_pos (by simp)
  · show f x ≤ 1 ↔ x ∈ O
    rw [← O.valuation_le_one_iff, ← hν]
    constructor
    · intro hx
      have hw : w (e x) ≤ w 1 := by rw [map_one, ← hFPow]; exact pow_le_one' hx _
      have hLeOne : ν x ^ n x ≤ 1 := by
        rw [hPowEq, ← map_one ν, ← map_one (algebraMap E F)]
        exact (hle _ _).2 hw
      by_contra hc
      push_neg at hc
      have : ν x ≤ ν x ^ n x := by
        calc ν x = ν x ^ 1 := (pow_one _).symm
          _ ≤ ν x ^ n x := pow_le_pow_right' hc.le (hn x)
      exact absurd (this.trans hLeOne) (not_le.2 hc)
    · intro hx
      have := mono x 1 (by rw [map_one]; exact hx)
      rwa [f1] at this

theorem compositum_valuation_of_joint_ring (hR : jointValuationRingExists) : ValuationExtension9 := by
  intro K L E F _ _ _ _ a b c ψ u w hcomp halg hAux
  obtain ⟨O, hO2, hOSpec2⟩ := hR K L E F a b c ψ u w hcomp halg hAux
  letI : Algebra K L := a.toAlgebra
  haveI hAlgebraic31 : Algebra.IsAlgebraic K L := halg
  letI : Algebra E F := ψ.toAlgebra
  have isAlgebraic_int_of_algebraic_number : ∀ y, IsAlgebraic E (c y) := by
    intro y
    obtain ⟨p, hp0, hpy⟩ := (hAlgebraic31.isAlgebraic y : IsAlgebraic K y)
    refine ⟨p.map b, (Polynomial.map_ne_zero_iff b.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def] at hpy
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hComp : (algebraMap E F).comp b = c.comp a := hcomp.1
    rw [hComp, ← Polynomial.hom_eval₂]
    exact (congrArg c hpy).trans (map_zero c)
  haveI hAlgebraic22 : Algebra.IsAlgebraic E F := by
    have hsub : Subfield.closure (Set.range c ∪ Set.range ψ) ≤ (algebraicClosure E F).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨e, rfl⟩)
      · exact mem_algebraicClosure_iff.2 (isAlgebraic_int_of_algebraic_number y)
      · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (R := E) e)
    rw [hcomp.2.2] at hsub
    exact ⟨fun x => mem_algebraicClosure_iff.1 (hsub (Subfield.mem_top x))⟩
  obtain ⟨v, hvw, hVSpec⟩ := valuation_extension_exists E F w O hOSpec2
  refine ⟨v, fun y => ?_, hvw⟩
  have hequiv : (v.comap c).IsEquiv u := by
    refine Valuation.isEquiv_iff_val_le_one.2 fun {y} => ?_
    rw [Valuation.comap_apply, hVSpec]
    exact hO2 y
  have hK : ∀ k, (v.comap c) (algebraMap K L k) = u (algebraMap K L k) := by
    intro k
    have hCA : c (a k) = ψ (b k) := (RingHom.congr_fun hcomp.1 k).symm
    rw [Valuation.comap_apply]
    exact (congrArg v hCA).trans ((hvw (b k)).trans (hAux k).symm)
  have := valuation_eq_of_equiv_agree_base (K := K) hequiv hK
  exact congrArg (fun v' : Valuation L ℝ≥0 => v' y) this

end ArithmeticCore.AbelianHeights2.Dual.ValuationExtension9

namespace ArithmeticCore.AbelianHeights2.Dual

public theorem compositum_valuation_extension : placeExtensionStep := fun _ =>
  ValuationExtension9.compositum_valuation_of_joint_ring (ValuationExtension9.joint_valuation_ring_of_no_unit_sum ValuationExtension9.small_product_sum_ne_one)

end ArithmeticCore.AbelianHeights2.Dual
