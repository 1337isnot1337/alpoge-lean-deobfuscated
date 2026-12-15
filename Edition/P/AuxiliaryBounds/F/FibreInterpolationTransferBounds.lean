/- Reading edition
Relates support fiber limits to fibre interpolation at infinity, shows cone models are
invariant under reindexing, and bounds the distance of a decomposed fibre interpolation
from a scaled point.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.AuxiliaryBounds.R.ReindexedShearInterpolation
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.R.RowShearBoundsAndConeSums
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.FibreTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem support_fiber_limit_eq_fibre_interp {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    supportFiberLimit p (Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (fun s => if h : ∃ v, ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = s then x (c h.choose) else 0) OnePoint.infty =
      fibreInterp p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendByZeroAtInfinity2 x) OnePoint.infty := by
  have hAlgMapInj : Function.Injective (algebraMap (ZMod p) (PrimeFieldClosure p)) := (algebraMap (ZMod p) (PrimeFieldClosure p)).injective
  have hcast : ∀ n : ℤ, embed2 (K := PrimeFieldClosure p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    intro n
    simp [embed2, map_intCast]
  have hinf : embed2 (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold fibreInterp
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (embed2 (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply supportFiberLimit_congr
  intro v hWitness
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
  have hex : ∃ i', ((c i' : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : PrimeFieldClosure p)) = (c i : PrimeFieldClosure p) := OnePoint.coe_injective hex.choose_spec
    apply hAlgMapInj
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (embed2 (K := PrimeFieldClosure p) p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective _
  simp only [hinv, extendByZeroAtInfinity2, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem cone_model_reindex {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsDecreasingProfile n (a k)) {F : SampleDomain → κ → ZMod (p ^ n)} (hF : Uniform2 F) :
    Cone.coneSum2 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.coneSum2 S n a F := by
  have hU := (nondegenerate_family_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, hFlat, hmem, -⟩ := exists_flatSubcone_of_indep hU.2 (x := fun k => layeredDigitSum S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.equivariant_polar_layered_digit_sum S (ha k)).outputNode _ (hU.1 k), (Cone.equivariant_polar_layered_digit_sum S (ha k)).eqv.perm_apply_eq_of_fixes_torsion (hU.1 k)⟩
  have h := hFlat.cone_sum_map e.toEmbedding (t := Finset.univ) (u := fun k => layeredDigitSum S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem decomposed_fibre_distance_bound (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T scale12 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i)) (hOneLeB5 : 1 ≤ scale12)
    (hLowerBound17 : ∀ i m μ, (b i m μ : ℝ) ≤ scale12) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ ∧
      b (none, component2) (m + 1) μ ≤ b (some (.inr j), component2) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / k ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
      (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (hCover18 : ∀ v, dist (w.reduce2 P (z v))
      (w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.reduce2 P x) (w.toBase5.coneSum2 P n (b ∘ Equiv.swap (none, component2) (some (.inr j), component2)) E) ≤ e) :
    dist (supportFiberLimit (P : ℕ) (Finset.univ.image fun v => ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)))
        (fun s => if h : ∃ v, ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)) = s then w.reduce2 P (z h.choose) else 0)
        OnePoint.infty)
      (w.reduce2 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * scale12 * T + k * e := by
  classical
  have := (w.core P).dense
  have hkPos : 0 < k := by omega
  have hij : ((none, component2) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), component2) := by simp
  set x' : ℤ → (w.core P).W'.M.F := shearedFieldElement (w.sys P h7) n b E (none, component2) (some (.inr j), component2) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hInftyNotMem : OnePoint.infty ∉ N := by
    simp [hN]
  have hThreeLeNCard : 3 ≤ N.card := hNcard ▸ hk
  have hDiffBound : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / N.card ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
      (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact hEval13 m μ hd
  have hBoundPos : 0 < scale12 := by linarith
  have hw := shear_interpolation_estimate_reindex (w.sys P h7) b N w.uniform_zilber_pink_of_reduction hT hn hij hcard hb hLowerBound17 hsupp hint hInftyNotMem hThreeLeNCard hDiffBound hBoundPos E hE
  have hinf := dist_interp_infty_swap_le (w.sys P h7) b N w.uniform_zilber_pink_of_reduction hT hn hij hcard hb hLowerBound17 hsupp hint hInftyNotMem hThreeLeNCard hDiffBound
    hBoundPos E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have hEvalEq : ∀ s : ℤ, w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).shiftIncrement (x' s) := by
    intro s
    rw [ZeroEstimates.Setup2.coneSum_eq_shiftIncrement w.toBase5 P h7]
    rfl
  set N' : Finset (OnePoint (algClosureZMod P)) := Finset.univ.image fun v => ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)) with hN'
  set y : OnePoint (algClosureZMod P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.coneSum2 (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, component2) (some (.inr j), component2) α) ω) with hM5
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hCover18 ⟨0, hkPos⟩)
  have e1 : dist (supportFiberLimit (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)) = s then w.reduce2 P (z h.choose) else 0)
      OnePoint.infty) (supportFiberLimit (P : ℕ) N' (fun s => (w.core P).shiftIncrement (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v hWitness
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
          have hex : ∃ i', ((c i' : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((c i : algClosureZMod P) : OnePoint (algClosureZMod P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← hEvalEq]
          exact hCover18 _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (supportFiberLimit (P : ℕ) N' (fun s => (w.core P).shiftIncrement (y s)) OnePoint.infty)
      ((w.core P).shiftIncrement ((k : ℝ≥0) • M₀)) ≤ 2 * scale12 * T := by
    have hh : supportFiberLimit (P : ℕ) N' (fun s => (w.core P).shiftIncrement (y s)) OnePoint.infty =
        (w.core P).shiftIncrement (supportFiberLimit (P : ℕ) N' y OnePoint.infty) :=
      supportFiberLimit_map (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).size2 Unit)
    have hR' : supportFiberLimit (P : ℕ) N' y OnePoint.infty = fibreInterp (P : ℕ) N (extendByZeroAtInfinity2 x') OnePoint.infty :=
      support_fiber_limit_eq_fibre_interp c hc x' hcong
    rw [hh, (w.core P).isometry_shift_increment.dist_eq, hR']
    exact hinf
  have hDistLeKMulE : dist ((w.core P).shiftIncrement ((k : ℝ≥0) • M₀)) (w.reduce2 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).shiftIncrement ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).shiftIncrement M₀ := by
      simp only [Core.shiftIncrement]
      exact FiniteRankModel.isoTransfer_smul _ _ _ _
    have hSwap := cone_model_reindex (w.sys P h7) (Equiv.swap (none, component2) (some (.inr j), component2))
      (a := b ∘ Equiv.swap (none, component2) (some (.inr j), component2)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hSwap
    have hM : (w.core P).shiftIncrement M₀ = w.toBase5.coneSum2 P n (b ∘ Equiv.swap (none, component2) (some (.inr j), component2)) E := by
      rw [ZeroEstimates.Setup2.coneSum_eq_shiftIncrement w.toBase5 P h7, hM5, hSwap]
      rfl
    rw [hi, w.prime_reduction_smul P, MetricCone.dist_smul_smul, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (supportFiberLimit (P : ℕ) N' (fun s => (w.core P).shiftIncrement (y s)) OnePoint.infty)
        ((w.core P).shiftIncrement ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * scale12 * T + k * e := by linarith

end ZeroEstimates.Field.Quantitative2.FibreTransfer
