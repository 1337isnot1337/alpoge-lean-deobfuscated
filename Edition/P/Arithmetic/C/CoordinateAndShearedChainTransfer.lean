/- Reading edition
Combines independence of complementary coordinates and interpolation splitting to transfer
coordinate estimates, then proves a sheared chain transfer bound using rapidly decreasing
moduli, distinct chain names and equivariance of translated copies.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace coordinateTransferEstimate

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ}

def restrictCoordinates {N : ℕ} (E : SampleDomain → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : SampleDomain → T → ZMod N :=
  fun ω b => E ω b

theorem indep_of_complementary_coordinates {N : ℕ} [NeZero N] {Δ : Type} {E : SampleDomain → Fin (n + 1) → ZMod N} {Z : SampleDomain → Δ}
    (hE : Uniform2 E)
    (hIndepEZ : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (pair2 (restrictCoordinates E T) Z) :=
  indep_pair_of_pair_indep (Uniform2.indep_of_avoiding_coordinate (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (hIndepEZ.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem nondegenerate_shear_and_truncate {N : ℕ} [NeZero N] {E : SampleDomain → Fin (n + 1) → ZMod N} (hE : Uniform2 E) (i : Fin n)
    (v : ℤ) :
    Uniform2 (shearAndTruncate E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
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

theorem scaled_level_up_fixed_by_stabilizer (L : OrderedLevels D η l) (growthLabelVertex : PrimeCoordinates.WindowParams p η l) {j : ℕ} (hj : j ≤ n)
    {E : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 E) : InFixedPolar (lowerScaleNN η l • (L.G j).up n E) ∧ Invariant2 E (lowerScaleNN η l • (L.G j).up n E) :=
  have h := ((L.good j).up_properties growthLabelVertex hj).1
  ⟨(h.inFixedPolar E hE).smul _, fixed_smul (h.eqv.invariant_of_uniform hE) _⟩

theorem split_common_generator_sum (hSumSplit7 : IndependentSumSplit) (hInterpolationSplit : InterpolationConstantSplit) (L : OrderedLevels D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : SampleDomain → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : SampleDomain → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (hIndexJ : ∀ a, J a = lowerScaleNN η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (growthLabelVertex : PrimeCoordinates.WindowParams p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : Uniform2 E) (hIndepEZ : Indep E Z)
    (hy : ∀ v, Invariant2 Z (y v))
    (T : Finset (Fin n)) : fiberInterpInt p c (fun v => coneSum T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • coneSum T J ⊞₂ fiberInterpInt p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), Uniform2 fun ω => E ω b :=
      fun b => Uniform2.one2 (E := fun α ω => E ω α) hE b
  have hPolarAndFixed : ∀ a, InFixedPolar (J a) ∧ Invariant2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hIndexJ]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hunif _)
  have hind : mutuallyIndep fun a (ω : SampleDomain) => E ω (Fin.castSucc a) :=
    (uniform_family_iff.1 (Uniform2.reindex3 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [coneSum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) :=
      indep_of_complementary_coordinates hE hIndepEZ (by simpa [Fin.castSucc_inj] using ha)
    have hT : Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (coneSum T J) :=
        (stabilizer_fixed_closed_subcone _).1.coneSum fun b hb =>
      (hPolarAndFixed b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : Invariant2 (pair2 (restrictCoordinates E (T.image Fin.castSucc)) Z) (fiberInterpInt p c y 0) := fixed_by_stabilizer_eval_int hc' hy' 0
    rw [hSumSplit7 hind (fun b => hPolarAndFixed b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist_box_and_assoc_of_indep hi (hPolarAndFixed a).1 (hPolarAndFixed a).2 hT (hy' v)).2.symm]
    rw [hIndexJ a, hInterpolationSplit L growthLabelVertex (Nat.sub_le n a) hc (hunif _) hi (fun v => fixed_box hT (hy' v)) _ 0,
        ih, smul_box,
      mul_smul, ← hIndexJ a]
    exact (dist_box_and_assoc_of_indep hi ((hPolarAndFixed a).1.smul k) (fixed_smul (hPolarAndFixed a).2 k) (fixed_smul hT k) hH).2

end coordinateTransferEstimate

open coordinateTransferEstimate in
theorem coordinate_average (hSumSplit7 : IndependentSumSplit) (hInterpolationSplit : InterpolationConstantSplit) (hLineSplit : InterpolationLineSplit) :
    coordinateTransferEstimate := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i growthLabelVertex ht hη hk hlk hc hE hIndepEZ hy
  have hunif : ∀ b : Fin (n + 1), Uniform2 fun ω => E ω b :=
      fun b => Uniform2.one2 (E := fun α ω => E ω α) hE b
  have hiLt := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (pair2 (fun ω => E ω i.succ) (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z)) :=
    (indep_of_complementary_coordinates hE hIndepEZ hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) := (h₁₂.pair_reassoc (indep_of_complementary_coordinates hE hIndepEZ hsucc)).1
  have hPair : Uniform2 (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    uniform_pair_iff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = lowerScaleNN η l • (L.G (n - (i + 1) + 1)).up n
      (linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        lowerScaleNN η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hIndexJ⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = lowerScaleNN η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hPolarAndFixed : ∀ a, InFixedPolar (J a) ∧ Invariant2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hIndexJ]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hunif _)
  have hPartitionFixed : Invariant2 (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) (coneSum O J) :=
      (stabilizer_fixed_closed_subcone _).1.coneSum fun b hb =>
    (hPolarAndFixed b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => shearAndTruncate E i v ω i) =
      linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [shearAndTruncate, linearCombo]
  have hFixedX : ∀ v, Invariant2 (pair2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((uniform_family_iff (E := fun a ω => shearAndTruncate E i v ω a)).1 (nondegenerate_shear_and_truncate hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine fixed_box ((scaled_level_up_fixed_by_stabilizer L growthLabelVertex (by omega) hS).2.mono fun ω ω' e => ?_)
      ((scaled_level_up_fixed_by_stabilizer L growthLabelVertex (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [linearCombo, pair2, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, InFixedPolar (x v) ∧ scaledLevelSum L n (shearAndTruncate E i v) = x v ⊞₂ coneSum O J := fun v => by
    obtain ⟨hS, hFix⟩ := (uniform_family_iff (E := fun a ω => shearAndTruncate E i v ω a)).1 (nondegenerate_shear_and_truncate hE i v)
    obtain ⟨selectedCoordinates, hSelectedCoordinatesEq⟩ : ∃ selectedCoordinates : Fin n → W.M.F, selectedCoordinates = fun a : Fin n =>
        lowerScaleNN η l • (L.G (n - a)).up n fun ω => shearAndTruncate E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, InFixedPolar (selectedCoordinates a) ∧ Invariant2 (fun ω => shearAndTruncate E i v ω a) (selectedCoordinates a) := fun a => by
      rw [hSelectedCoordinatesEq]; exact scaled_level_up_fixed_by_stabilizer L growthLabelVertex (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, hKFam, hmem, hN⟩ := exists_flatSubcone_of_indep hFix hm
    have hTranslated : scaledLevelSum L n (shearAndTruncate E i v) = coneSum Finset.univ selectedCoordinates := by rw [hSelectedCoordinatesEq]; rfl
    have hon : selectedCoordinates i = lowerScaleNN η l • (L.G (n - (i + 1) + 1)).up n
        (linearCombo (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [hSelectedCoordinatesEq]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have hBoxEq : coneSum O selectedCoordinates = coneSum O J := by
      simp only [coneSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [hSelectedCoordinatesEq, hIndexJ]
      simp [shearAndTruncate, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [hTranslated, hSumSplit7 hFix hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hEraseEq : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have hWeightSucc : selectedCoordinates ⟨i + 1, h⟩ = lowerScaleNN η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [hSelectedCoordinatesEq]
        simp only [shearAndTruncate, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = selectedCoordinates i ⊞₂ selectedCoordinates ⟨i + 1, h⟩ := by rw [hx, hon, hWeightSucc]
      refine ⟨hxv ▸ hN _ (hKFam.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [hSumSplit7 hFix hm hi', ← FlatSubcone.box_assoc2 hKFam (hmem i) (hmem _)
        (IsBoxCone.coneSum ⟨hKFam.zero, hKFam.smul, hKFam.box⟩ fun a _ => hmem a), hEraseEq, hBoxEq, hxv]
    · have hEraseEq : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = selectedCoordinates i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [LevelFunction.up, MetricCone.smul_zero2, box_zero]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [hEraseEq, hBoxEq, hxv]⟩
  have hTranslatedAddFixed : ∀ (v : ℤ) (w : W.M.F), Invariant2 Z w → scaledLevelSum L n (shearAndTruncate E i v) ⊞₂ w =
      x v ⊞₂ (coneSum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist_box_and_assoc_of_indep hind (hsplit v).1 (hFixedX v) hPartitionFixed
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : Invariant2 Z (fiberInterpInt p c y 0) := fixed_by_stabilizer_eval_int hc' hy 0
  have hFixedY : ∀ v, Invariant2 (pair2 (restrictCoordinates E (O.image Fin.castSucc)) Z) (coneSum O J ⊞₂ y v) := fun v =>
    fixed_box hPartitionFixed ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have hMain := hLineSplit L growthLabelVertex (by omega) hk hc hPair hind hFixedY hx 0
  have hKNe : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => scaledLevelSum L n (shearAndTruncate E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (coneSum O J ⊞₂ y v) from
      funext fun v => hTranslatedAddFixed _ _ (hy v), hMain.1,
          split_common_generator_sum hSumSplit7 hInterpolationSplit L J hIndexJ growthLabelVertex hc hE hIndepEZ hy O,
    hTranslatedAddFixed 0 _ (fixed_smul hH _), smul_box, smul_box, smul_smul, inv_mul_cancel₀ hKNe, one_smul]
  refine (dist_box_le_add_dist _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ hKNe, one_smul], dist_smul_smul2,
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

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShearedChainTransferBound

theorem dist_finsetBoxSum_le_sum_dist {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (s : Finset σ)
    (x y : σ → X) :
    dist (coneSum s x) (coneSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [coneSum, coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_le_add_dist _ _ _ _).trans (add_le_add le_rfl ih)

theorem nondegenerate_coord3 {k N : ℕ} [NeZero N] {E : SampleDomain → Fin k → ZMod N} (hE : Uniform2 E) (a : Fin k) :
    Uniform2 fun ω => E ω a :=
  hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem nondegenerate_shear_and_truncate {n N : ℕ} [NeZero N] {E : SampleDomain → Fin (n + 1) → ZMod N} (hE : Uniform2 E) (i : Fin n)
    (v : ℤ) :
    Uniform2 (shearAndTruncate E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (uniform_fibers_surjective_add_hom φ surj)

theorem modulus_strictAnti_on_chain {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hIndexJ : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hTwoLe7 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hIndexJ (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast hTwoLe7 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem chain_name_ne_of_index_ne {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q) {J : ℝ} (hIndexJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hTwoLe7 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := hTwoLe7 a
  have := hTwoLe7 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := modulus_strictAnti_on_chain hIndexJ hq hTwoLe7 h' hb
    omega
  · have := modulus_strictAnti_on_chain hIndexJ hq hTwoLe7 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]

theorem smul_transfer {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l)
    (h : PrimeCoordinates.WindowParams p η l)
    {F : SampleDomain → Fin n → ZMod (p ^ n)} (hF : Uniform2 F) (g : RenamingGroup) : g • scaledLevelSum L n F =
        scaledLevelSum L n (rename2 g F) := by
  rw [scaledLevelSum, scaledLevelSum, smul_finset_box_sum]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).up_properties h (Nat.sub_le n a)).1.eqv g _ (nondegenerate_coord3 hF a)]
  rfl

theorem scaled_level_dist_le_half {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l)
    (h : PrimeCoordinates.WindowParams p η l) (hN : CutParameters p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : SampleDomain → ZMod (p ^ n)}
    (hA : Uniform2 A) (hC : Uniform2 C) (hτ : prob (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (lowerScaleNN η l • (L.G j).up n A) (lowerScaleNN η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).up_properties h hj
  have hIndexJ : 16 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hIndexJ
  have hInvNonneg4 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have hTwoJInvNonneg : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hInvNonneg4 hi 3
    norm_num at this ⊢
    linarith
  have m := dist_le_entropy_of_approx_le (eqv_smul r.1.eqv (lowerScaleNN η l)) (app_le_app_iff.1 (r.2.2.1.smul (lowerScaleNN η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.partitionEntropy.1.trans hN.partitionEntropy.2.2
  have hlo : (lowerScaleNN η l : ℝ) ≤ l := by
    rw [lowerScaleNN, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.conditionalEntropy_le_error_bound
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have hCoeNonneg : (0 : ℝ) ≤ lowerScaleNN η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end ShearedChainTransferBound

theorem shifted_box_estimate : ShearedChainTransferBound := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hTwoLe7 hI hu hA hv hE hF2
  have hIndexJ : 16 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have hVertexLeft := (c.top_and_neg_decomposition i).1
  have hVertexRight := (c.top_and_neg_decomposition i).2
  set g := (c.box i).g v with hg
  have hRenaming : Renaming g.1 I := by
    refine ((c.box i).reindex2 v).mono ?_
    rw [hVertexLeft, hVertexRight]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → rename2 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).rename_invariant v
      rw [hVertexRight] at this
      rcases a with ⟨a, ha2⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.rename_eq_of_disjoint ((c.box i).reindex2 v) ?_ (coord_dependsOn_singleton _ _)
      rw [hVertexLeft, hVertexRight, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLe7 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLe7 ha' a.2.le hi1⟩
  have hRenameEq : rename2 g (c.X i) = shift2 (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω := by
    have := (c.box i).hRenameShift v
    rw [hVertexLeft, hVertexRight] at this
    exact this
  have hDetermined : ∀ a : ℕ, a ≤ n → determinedBy (c.X a) (restrictTo I) := fun a ha =>
    RenamingInvariance.determinedBy_restrictTo_of_dependsOn ((coord_dependsOn_singleton _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      determinedBy (fun ω a => project2 (p ^ n) (lift2 (c.X (f a))) ω) (restrictTo I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((lift2 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((lift2 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [lift2, lift2, hDetermined _ (hf a) ω ω' e]
  have hB : Uniform2 (shearAndTruncate E i v) := ShearedChainTransferBound.nondegenerate_shear_and_truncate hE i v
  have hBI : Indep (shearAndTruncate E i v) (restrictTo I) :=
    TowerApproximation.indep_of_determined_left hF2 fun ω ω' e => by unfold shearAndTruncate; rw [e]
  have hDetInverse : determinedBy (restrictTo I) (rename2 g⁻¹ (restrictTo I)) := by
    have d : determinedBy (rename2 g (restrictTo I)) (restrictTo I) :=
      RenamingInvariance.determinedBy_restrictTo_of_dependsOn (Locality.dependsOn_rename hRenaming fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [inv_rename_cancel] using EquivariantIndependence.determinedBy_rename d g⁻¹
  have hF : Uniform2 (rename2 g⁻¹ (shearAndTruncate E i v)) := hB.rename2 g⁻¹
  have hFI : Indep (rename2 g⁻¹ (shearAndTruncate E i v)) (restrictTo I) := TowerApproximation.indep_of_determined_right (hBI.rename2 g⁻¹) hDetInverse
  set F' : SampleDomain → Fin n → ZMod (p ^ n) := fun ω a =>
      rename2 g⁻¹ (shearAndTruncate E i v) ω a + project2 _ (lift2 (c.X a)) ω with hFPrimeDef
  have hF' : Uniform2 F' := (TowerApproximation.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smul_box2, smul_box2, ShearedChainTransferBound.smul_transfer L hP hF' g,
      ShearedChainTransferBound.smul_transfer L hP hF g,
    rename_inv_cancel] at key
  have hC : ∀ ω a, rename2 g F' ω a = shearAndTruncate E i v ω a + project2 _ (lift2 (rename2 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (rename_inv_cancel g (shearAndTruncate E i v)) ω) a]
    rfl
  have hAU : Uniform2 (shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v) :=
    ShearedChainTransferBound.nondegenerate_shear_and_truncate (TowerApproximation.shift hE hF2
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v ω a) =
      fun ω => rename2 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [shearAndTruncate, ha]
  have hNonzero : c.name i ≠ c.name (i + 1) := ShearedChainTransferBound.chain_name_ne_of_index_ne c hJ1 hq hTwoLe7 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω :=
    TowerApproximation.indep_of_determined_right (FiniteProbability.indep_coord_of_digit_index_ne hNonzero) fun ω ω' e => by simp only [lift2, e]
  have hIndep := shift_wraparound_prob_le (FiniteProbability.nondegenerate_coord (hTwoLe7 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [lift2]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have hDiffImp : ∀ ω, shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v ω i ≠ rename2 g F' ω i →
      lift2 (shift2 (c.X i) fun ω => (v : ℤ) * lift2 (c.X (i + 1)) ω) ω ≠ lift2 (c.X i) ω + (v : ℤ) * lift2
               (c.X (i + 1)) ω := by
    intro ω hNonzero heq
    apply hNonzero
    rw [hC, hRenameEq]
    have e1 : lift2 (c.X (i.castSucc : ℕ)) ω = lift2 (c.X i) ω := rfl
    have e2 : lift2 (c.X (i.succ : ℕ)) ω = lift2 (c.X (i + 1)) ω := rfl
    simp only [shearAndTruncate, project2, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have hqPos : (0 : ℝ) < q i := by
      have := hTwoLe7 i
      exact_mod_cast (by omega : 0 < q i)
    have hqBound := hq i i.2
    have hJPos : 0 < J := by linarith
    have hInvNonneg4 : 0 ≤ J⁻¹ := inv_nonneg.2 hJPos.le
    have hJInvLeOne : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one hInvNonneg4 hJInvLeOne (by norm_num : 3 ≤ 5)
      have := pow_nonneg hInvNonneg4 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ hqPos]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (TowerApproximation.prob_mono hDiffImp).trans (hIndep.trans bound)
  refine (dist_triangle _ (scaledLevelSum L n (rename2 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_box_le_left _ _ _).trans ((ShearedChainTransferBound.dist_finsetBoxSum_le_sum_dist _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact ShearedChainTransferBound.scaled_level_dist_le_half L hP hN (Nat.sub_le _ _) (ShearedChainTransferBound.nondegenerate_coord3 hAU i)
    (ShearedChainTransferBound.nondegenerate_coord3 (hF'.rename2 g) i) hτ

end ArithmeticCore.E.Admissible9

end

end
