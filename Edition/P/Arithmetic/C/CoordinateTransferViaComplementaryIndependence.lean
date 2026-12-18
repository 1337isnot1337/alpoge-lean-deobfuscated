/- Reading edition
Proves the coordinate transfer estimate by restricting random coordinates to subsets,
showing one omitted coordinate stays independent of the rest, keeping nondegeneracy under
shears, and splitting interpolated sums with a common generator.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShearedInterpolationEstimate

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ}

def restrictCoordinates {N : ℕ} (E : SampleDomain → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : SampleDomain → T → ZMod N :=
  fun ω b => E ω b

theorem indep_of_complementary_coordinates {N : ℕ} [NeZero N] {Δ : Type} {E : SampleDomain → Fin (n + 1) → ZMod N} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (hIndepPairZ : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (pair2 (restrictCoordinates E T) Z) :=
  indep_pair_of_pair_indep (Uniform2.indep_of_avoiding_coordinate (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (hIndepPairZ.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem nondegenerate_coordinate_shift {N : ℕ} [NeZero N] {E : SampleDomain → Fin (n + 1) → ZMod N} (hE : Uniform2 E) (i : Fin n) (v : ℤ) :
    Uniform2 (shearAndTruncate E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (uniform_fibers_surjective_add_hom f hf)

variable {l : ℝ≥0} {η : ℝ} {D : WeightedSupportSystem W}

theorem scaled_level_up_fixed_by_stabilizer (L : OrderedLevels D η l) (growthLabelVertex : PrimeCoordinates.WindowParams p η l) {j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 E) : InFixedPolar (lowerScaleNN η l • (L.G j).up n E) ∧ Invariant2 E (lowerScaleNN η l • (L.G j).up n E) :=
  have h := ((L.good j).up_properties growthLabelVertex hj).1
  ⟨(h.inFixedPolar E hE).smul _, fixed_smul (h.eqv.invariant_of_uniform hE) _⟩

theorem split_common_generator_sum (hIndependentSplit : IndependentSumSplit) (hConstantSplit : InterpolationConstantSplit) (L : OrderedLevels D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : SampleDomain → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : SampleDomain → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (hIndexJ : ∀ a, J a = lowerScaleNN η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (growthLabelVertex : PrimeCoordinates.WindowParams p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : Uniform2 E) (hIndepPairZ : Indep E Z) (hy : ∀ v, Invariant2 Z (y v))
    (T : Finset (Fin n)) : fiberInterpInt p c (fun v => coneSum T J ⊞₂ y v) 0 = (k : ℝ≥0) • coneSum T J ⊞₂ fiberInterpInt p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), Uniform2 fun ω => E ω b := fun b => Uniform2.one2 (E := fun α ω => E ω α) hE b
  have hPolarAndFixed : ∀ a, InFixedPolar (J a) ∧ Invariant2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hIndexJ]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hunif _)
  have hind : mutuallyIndep fun a (ω : SampleDomain) => E ω (Fin.castSucc a) :=
    (uniform_family_iff.1 (Uniform2.reindex3 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [coneSum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) :=
      indep_of_complementary_coordinates hE hIndepPairZ (by simpa [Fin.castSucc_inj] using ha)
    have hT : Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (coneSum T J) := (stabilizer_fixed_closed_subcone _).1.coneSum fun b hb =>
      (hPolarAndFixed b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (fiberInterpInt p c y 0) := fixed_by_stabilizer_eval_int hc' hy' 0
    rw [hIndependentSplit hind (fun b => hPolarAndFixed b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist_box_and_assoc_of_indep hi (hPolarAndFixed a).1 (hPolarAndFixed a).2 hT (hy' v)).2.symm]
    rw [hIndexJ a, hConstantSplit L growthLabelVertex (Nat.sub_le n a) hc (hunif _) hi (fun v => fixed_box hT (hy' v)) _ 0, ih, smul_box,
      mul_smul, ← hIndexJ a]
    exact (dist_box_and_assoc_of_indep hi ((hPolarAndFixed a).1.smul k) (fixed_smul (hPolarAndFixed a).2 k) (fixed_smul hT k) hH).2

end ShearedInterpolationEstimate

open ShearedInterpolationEstimate in
theorem coordinate_average (hIndependentSplit : IndependentSumSplit) (hConstantSplit : InterpolationConstantSplit) (hLineSplit : InterpolationLineSplit) : ShearedInterpolationEstimate := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i growthLabelVertex ht hη hk hlk hc hE hIndepPairZ hy
  have hunif : ∀ b : Fin (n + 1), Uniform2 fun ω => E ω b := fun b => Uniform2.one2 (E := fun α ω => E ω α) hE b
  have hiLt := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (pair2 (fun ω => E ω i.succ) (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z)) :=
    (indep_of_complementary_coordinates hE hIndepPairZ hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) := (h₁₂.pair_reassoc (indep_of_complementary_coordinates hE hIndepPairZ hsucc)).1
  have hPair : Uniform2 (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    uniform_pair_iff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = lowerScaleNN η l • (L.G (n - (i + 1) + 1)).up n
      (linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        lowerScaleNN η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hIndexJ⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = lowerScaleNN η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hPolarAndFixed : ∀ a, InFixedPolar (J a) ∧ Invariant2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hIndexJ]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hunif _)
  have hFixed : Invariant2 (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) (coneSum O J) := (stabilizer_fixed_closed_subcone _).1.coneSum fun b hb =>
    (hPolarAndFixed b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => shearAndTruncate E i v ω i) = linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [shearAndTruncate, linearCombo]
  have hFixedX : ∀ v, Invariant2 (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((uniform_family_iff (E := fun a ω => shearAndTruncate E i v ω a)).1 (nondegenerate_coordinate_shift hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine fixed_box ((scaled_level_up_fixed_by_stabilizer L growthLabelVertex (by omega) hS).2.mono fun ω ω' e => ?_)
      ((scaled_level_up_fixed_by_stabilizer L growthLabelVertex (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [linearCombo, pair2, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, InFixedPolar (x v) ∧ scaledLevelSum L n (shearAndTruncate E i v) = x v ⊞₂ coneSum O J := fun v => by
    obtain ⟨hS, hFix⟩ := (uniform_family_iff (E := fun a ω => shearAndTruncate E i v ω a)).1 (nondegenerate_coordinate_shift hE i v)
    obtain ⟨slotWeights, hWeightsDef⟩ : ∃ slotWeights : Fin n → W.M.F, slotWeights = fun a : Fin n => lowerScaleNN η l • (L.G (n - a)).up n fun ω => shearAndTruncate E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, InFixedPolar (slotWeights a) ∧ Invariant2 (fun ω => shearAndTruncate E i v ω a) (slotWeights a) := fun a => by
      rw [hWeightsDef]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, hKFam, hmem, hN⟩ := exists_flatSubcone_of_indep hFix hm
    have hTranslated : scaledLevelSum L n (shearAndTruncate E i v) = coneSum Finset.univ slotWeights := by rw [hWeightsDef]; rfl
    have hon : slotWeights i = lowerScaleNN η l • (L.G (n - (i + 1) + 1)).up n
        (linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [hWeightsDef]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have hBoxEq : coneSum O slotWeights = coneSum O J := by
      simp only [coneSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [hWeightsDef, hIndexJ]
      simp [shearAndTruncate, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [hTranslated, hIndependentSplit hFix hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hEraseEq : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have hWeightSucc : slotWeights ⟨i + 1, h⟩ = lowerScaleNN η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [hWeightsDef]
        simp only [shearAndTruncate, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = slotWeights i ⊞₂ slotWeights ⟨i + 1, h⟩ := by rw [hx, hon, hWeightSucc]
      refine ⟨hxv ▸ hN _ (hKFam.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [hIndependentSplit hFix hm hi', ← FlatSubcone.box_assoc2 hKFam (hmem i) (hmem _)
        (IsBoxCone.coneSum ⟨hKFam.zero, hKFam.smul, hKFam.box⟩ fun a _ => hmem a), hEraseEq, hBoxEq, hxv]
    · have hEraseEq : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = slotWeights i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [LevelFunction.up, MetricCone.smul_zero2, box_zero]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [hEraseEq, hBoxEq, hxv]⟩
  have hAddEq : ∀ (v : ℤ) (w : W.M.F), Invariant2 Z w → scaledLevelSum L n (shearAndTruncate E i v) ⊞₂ w = x v ⊞₂ (coneSum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist_box_and_assoc_of_indep hind (hsplit v).1 (hFixedX v) hFixed (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : Invariant2 Z (fiberInterpInt p c y 0) := fixed_by_stabilizer_eval_int hc' hy 0
  have hFixedY : ∀ v, Invariant2 (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) (coneSum O J ⊞₂ y v) := fun v =>
    fixed_box hFixed ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have hMain := hLineSplit L growthLabelVertex (by omega) hk hc hPair hind hFixedY hx 0
  have hKNe : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => scaledLevelSum L n (shearAndTruncate E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (coneSum O J ⊞₂ y v) from
      funext fun v => hAddEq _ _ (hy v), hMain.1, split_common_generator_sum hIndependentSplit hConstantSplit L J hIndexJ growthLabelVertex hc hE hIndepPairZ hy O,
    hAddEq 0 _ (fixed_smul hH _), smul_box, smul_box, smul_smul, inv_mul_cancel₀ hKNe, one_smul]
  refine (dist_box_le_add_dist _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ hKNe, one_smul], dist_smul_smul2,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hEtaT : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (fiberInterpInt p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [hMain.2, upperWindow, lo]
    have hLSqLe : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hEtaT (sq_nonneg _))
          (by linarith [growthLabelVertex.eta_lt_quarter]) (by linarith [growthLabelVertex.eta_pos]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have hDistInterp : dist (fiberInterpInt p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := fiberInterpInt p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (fiberInterpInt p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left hDistInterp (by positivity)
    _ = 2 / t := by field_simp

end ArithmeticCore.E.PreliminaryApproximation
