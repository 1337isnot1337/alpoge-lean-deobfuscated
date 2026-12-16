/- Reading edition
Proves nonarchimedean valuations bound algebraic integers by one, finds denominators
clearing algebraic numbers, and shows that algebraicity of level-three theta ratios yields
the specialness criterion for points.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Datum2
open Top (TriBits)
open Transfer4 (RulePiece)


theorem nonarch_le_one_of_integral2 {ν : AbsoluteValue ℂ ℝ} (add7 : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => add7.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have hPDegZero : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [hPDegZero] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hPDegZero, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := add7.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem valuation_nat_eq_one {p : ℕ} (v : RulePiece p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.add7.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have hmVal : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.add7 ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm hmVal ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem exists_denominator_integral5 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this

theorem exists_level_growth {D : Datum2} (C : D.ThetaFamilyData) {k : TriBits} {y : Vec2 D.n ℝ} (hBounds2 : C.Support2 k y) :
    ∃ N, 0 < N ∧ ∀ p (v : RulePiece p), ¬ p ∣ N → One v k → SourceHypotheses.Good C v y := by
  obtain ⟨hy, hfd, -, hr⟩ := hBounds2
  haveI := hfd
  have hd : ∀ i j : Fin (C.r 3), ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * (C.θ 3 y i / C.θ 3 y j)) := by
    intro i j
    have hint : IsIntegral ℚ (C.θ 3 y i / C.θ 3 y j) := by
      have : IsIntegral ℚ (⟨_, hr i j⟩ : k) := .of_finite ℚ _
      exact this.map k.val
    exact exists_denominator_integral5 hint
  choose d hDPos9 hdi using hd
  refine ⟨∏ i, ∏ j, d i j, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hDPos9 i j,
    fun p v hp hValProp => ⟨hy, ?_, fun i j ε hε => hValProp.2 _ (hr i j) ε hε⟩⟩
  have hle : ∀ i j, v.ν (C.θ 3 y i / C.θ 3 y j) ≤ 1 := fun i j => by
    have h1 := nonarch_le_one_of_integral2 v.add7 (hdi i j)
    have hpNotDvd : ¬ p ∣ d i j := fun h => hp (dvd_trans h (dvd_trans
      (Finset.dvd_prod_of_mem (fun j => d i j) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, d i j) (Finset.mem_univ i))))
    rwa [map_mul, valuation_nat_eq_one v hpNotDvd, one_mul] at h1
  have hValMax : ∀ i j, C.θ 3 y i ≠ 0 → v.ν (C.θ 3 y j) ≤ v.ν (C.θ 3 y i) := fun i j hi => by
    have : C.θ 3 y j = C.θ 3 y j / C.θ 3 y i * C.θ 3 y i := (div_mul_cancel₀ _ hi).symm
    rw [this, map_mul]
    exact mul_le_of_le_one_left (v.ν.nonneg _) (hle j i)
  obtain ⟨T, hT, hTSpec⟩ := (C.base 3 (by norm_num) dvd_rfl).1.model.ratIndicator y hy
  refine ⟨T, hT, ?_⟩
  have hThetaNe : ∀ i ∈ T, C.θ 3 y i ≠ 0 := fun i hi => Finset.prod_ne_zero_iff.1 hTSpec i hi
  have hnm : ∀ i ∈ T, v.ν (C.θ 3 y i) = Transfer4.digitIndex C v y := fun i hi => by
    haveI : Nonempty (Fin (C.r 3)) := ⟨i⟩
    unfold Transfer4.digitIndex
    exact le_antisymm (le_ciSup (f := fun j => v.ν (C.θ 3 y j)) (Finite.bddAbove_range _) i) (ciSup_le fun j => hValMax i j (hThetaNe i hi))
  have hValProd : ∀ s : Finset (Fin (C.r 3)), v.ν (∏ i ∈ s, C.θ 3 y i) = ∏ i ∈ s, v.ν (C.θ 3 y i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]
  rw [hValProd, Finset.prod_congr rfl hnm, Finset.prod_const]

theorem ratio_eq_of_proportional4 {κ : Type} {a b : κ → ℂ} (h : Siegel2.NonzeroScalarProportional a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem exists_field_of_algebraic_ratios {D : Datum2} (C : D.ThetaFamilyData) {x : Vec2 D.n ℝ} (hx : x ∈ D.X)
    (halg : ∀ i j, IsIntegral ℚ (C.θ 3 x i / C.θ 3 x j)) :
    ∃ k, C.Support2 k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.GaloisCompatibleData τ x x u → Invariant2 k τ := by
  set S : Set ℂ := insert (C.ζ 3) (Set.range fun idxPair : Fin (C.r 3) × Fin (C.r 3) => C.θ 3 x idxPair.1 / C.θ 3 x idxPair.2)
    with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro z (rfl | ⟨idxPair, rfl⟩)
    · exact (C.base 3 (by norm_num) dvd_rfl).2.isIntegral
    · exact halg _ _
  refine ⟨IntermediateField.adjoin ℚ S, ⟨hx, hfd, IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _),
    fun i j => IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩, fun τ u hτ hm => ?_⟩
  have hc3 : sameValueAt 3 (u 3) 1 := (C.wf τ x x u hm).2.2.1
  have hconj := (C.ex 3 τ (by norm_num) dvd_rfl hτ).2 x x u hm hc3
  have hr : ∀ i j, τ (C.θ 3 x i / C.θ 3 x j) = C.θ 3 x i / C.θ 3 x j := fun i j => by
    rw [map_div₀]; exact (ratio_eq_of_proportional4 hconj.2.2 i j).symm
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨idxPair, rfl⟩
    · exact hτ
    · exact hr _ _
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem special_of_algebraic_theta_ratios (h : ∀ (D : Datum2) (C : D.ThetaFamilyData) (x : Vec2 D.n ℝ), D.IsSpecialPoint x → ∀ i j, IsIntegral ℚ (C.θ 3 x i / C.θ 3 x j)) :
    unipotentGrowth := fun D C => ⟨fun _ _ hBounds2 => exists_level_growth C hBounds2, fun x hx => exists_field_of_algebraic_ratios C hx.1 (h D C x hx)⟩

end PureShimura2.hasTranslationInvariantSize
