/- Reading edition
Defines eigenvalue bounds for periodic functions of gradings and proves stability under
addition, negation, controlled approximation, commuting actions, and finite partitions of
indexed families.
-/

module

public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.PrimeCoordinates.G.GradedSL2ModelData
import P.CoordinateModels.P.PeriodicFloorFunctionAlgebra

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates ScaledFloor
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {X : Type} [MeasurableSpace X]

def ApproxPrimeShift {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def GradingRep.PrimeFiltrationFamily (N : GradingRep M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, CountablyValued f → ApproxPrimeShift p D f → IsEigen (N.subst_computed_inputs f) y y (c / (p : ℝ) ^ D)

namespace GradingRep.PrimeFiltrationFamily
variable {N N' : GradingRep M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem of_cancels (h : N.CancelsOnSteps y) : N.PrimeFiltrationFamily p D 0 y := fun f _ _ =>
    by simpa using IsEigen.of_stab fun a => GradingRep.stab_diagonal (n := N) (h a) f
theorem mono (h : N.PrimeFiltrationFamily p D c y) (hc : c ≤ c') : N.PrimeFiltrationFamily p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem neg2 (h : N.PrimeFiltrationFamily p D c y) : N.neg2.PrimeFiltrationFamily p D c y := fun f hf hp => by
  rw [GradingRep.neg_calc]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.PrimeFiltrationFamily p D c y) (h' : N.PrimeFiltrationFamily p D c' y') : N.PrimeFiltrationFamily p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem controlled_approx_of_same_point (h : N.PrimeFiltrationFamily p D c y) (h' : ControlledApprox y y' (c' / (p : ℝ) ^ D)) : N.PrimeFiltrationFamily p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).trans_approx_right h').trans_approx_left h'.symm using 1
  ring
theorem scaleParameter (h : N.PrimeFiltrationFamily p D c y) {u : (Compatibility M)ˣ} (hu : N.commutesWithCalc u.1) : N.PrimeFiltrationFamily p D c (unitAction2 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem map_iff2 {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) : (N.map h).PrimeFiltrationFamily p D c (mapFilt h y) ↔
    N.PrimeFiltrationFamily p D c y := by simp only [GradingRep.PrimeFiltrationFamily, ← GradingRep.map_calc, eigen_mapFilt_iff]
theorem field_point_ext_of_base_change (hy : N'.CancelsOnSteps y) (h₁ : N'.CancelsOnSteps N.up) (h₂ : N'.CancelsOnSteps N.down2)
    (h : N.PrimeFiltrationFamily p D c (y ⊞₂ N'.up)) : N.PrimeFiltrationFamily p D c y := fun f hf hp =>
  (h f hf hp).field_point_ext_of_base_change N'.of_equiv2 hy hy (GradingRep.commutesWithCalc_iff.1 (GradingRep.commutesWithCalc_of_cancels (n := N') (m := N) h₁ h₂ f)).2
end GradingRep.PrimeFiltrationFamily

section Cell
variable {C : MeasureLattice X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : IsL2Measurable C h₁) (H₂ : IsL2Measurable C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem IsL2Measurable.add : IsL2Measurable C (h₁ + h₂) := ⟨H₁.measurable_coe_real.add H₂.measurable_coe_real, H₁.mem.add H₂.mem⟩
include H₁ in
theorem IsL2Measurable.mul (a : ℝ) : IsL2Measurable C fun x => a * h₁ x := ⟨H₁.measurable_coe_real.const_mul a, H₁.mem.const_mul a⟩
theorem eigen_comp_pair (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y)
    {φ : ℝ × ℝ → K} (hφ : CountablyValued φ) (p₁ : ∀ b, ApproxPrimeShift p D fun a => φ (a, b))
    (p₂ : ∀ a, ApproxPrimeShift p D fun b => φ (a, b)) :
    IsEigen (funCalc C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : CountablyValued (1 : ℝ → K) ∧ ApproxPrimeShift p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have hIndicatorProperties : ∀ T : Set ℝ, MeasurableSet T → CountablyValued (T.indicator (1 : ℝ → K) ∘ reduce2 p D) ∧ ApproxPrimeShift p D
      (T.indicator (1 : ℝ → K) ∘ reduce2 p D) :=
    fun T hT => ⟨(CountablyValued.indicator3 hT).comp (measurable_periodicReduction p D), (periodic_periodicReduction p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (reduce2 p D (h₁ x), reduce2 p D (h₂ x)) from
    funext fun x => (periodic_apply_reduction (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (periodic_apply_reduction (f := fun a => φ (a, reduce2 p D (h₂ x))) (p₁ _) _).symm]
  refine eigen_comp_of_measurable_generated
    (S := {F | ∃ f g : ℝ → K, CountablyValued f ∧ ApproxPrimeShift p D f ∧ CountablyValued g ∧ ApproxPrimeShift p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurable_of_preimage_indicators fun T hT =>
        ⟨T.indicator 1 ∘ reduce2 p D, 1, (hIndicatorProperties T hT).1, (hIndicatorProperties T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => reduce2 p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurable_of_preimage_indicators fun T hT =>
        ⟨1, T.indicator 1 ∘ reduce2 p D, one.1, one.2, (hIndicatorProperties T hT).1, (hIndicatorProperties T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => reduce2 p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, hgEq6, rfl⟩ _ ⟨f', g', hf', pf', hg', hGPrimeProp, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (hgEq6 a) (hGPrimeProp a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.measurable_coe_real).map₂ (hg.comp H₂.measurable_coe_real) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, hgEq6, rfl⟩
    rw [funCalc_mul (hf.comp H₁.measurable_coe_real) (hg.comp H₂.measurable_coe_real), ← ofL2_calc H₁ hf, ← ofL2_calc H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg hgEq6)
theorem add_of_families (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y) :
    (ofL2Function (H₁.add H₂)).PrimeFiltrationFamily p D (c + c') y := fun f hf hp => by
  rw [ofL2_calc _ hf]
  exact eigen_comp_pair H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem tor_add_approx (hp : p ≠ 0) (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y)
    (t : Kˣ) :
    ControlledApprox (unitAction2 ((ofL2Function (H₁.add H₂)).tor p D t) • y)
      (unitAction2 ((ofL2Function H₁).tor p D t * (ofL2Function H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => scaledFloor p D (q.1 + q.2) - scaledFloor p D q.1 - scaledFloor p D q.2
  have hECountablyValued : CountablyValued e := (((simple_scaledFloor p D).comp (measurable_fst.add measurable_snd)).map₂
    ((simple_scaledFloor p D).comp measurable_fst) (· - ·)).map₂
    ((simple_scaledFloor p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, IsEigen (funCalc C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => eigen_comp_pair H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (hECountablyValued.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, scaledFloor_add_step hq, scaledFloor_add_step hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, scaledFloor_add_step hq, scaledFloor_add_step hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : CountablyValued f := (hECountablyValued.comp (H₁.measurable_coe_real.prodMk H₂.measurable_coe_real)).map (t ^ ·)
  have s : CountablyValued fun a => (t : K) ^ scaledFloor p D a := (simple_scaledFloor p D).map _
  set T := (ofL2Function H₁).tor p D t * (ofL2Function H₂).tor p D t
  set T₀ := (ofL2Function (H₁.add H₂)).tor p D t
  have s2 : CountablyValued ((fun a => (t : K) ^ scaledFloor p D a) ∘ h₁ * (fun a => (t : K) ^ scaledFloor p D a) ∘ h₂) :=
    (s.comp H₁.measurable_coe_real).map₂ (s.comp H₂.measurable_coe_real) (· * ·)
  have key : T₀.1 = T.1 * funCalc C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, GradingRep.tor_val, ofL2_calc _ s]
    rw [← funCalc_mul (s.comp H₁.measurable_coe_real) (s.comp H₂.measurable_coe_real),
      ← funCalc_mul s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (Compatibility M)ˣ := T⁻¹ * T₀
  have hu : u.1 = funCalc C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (approx_unitAction_iff.2 ⟨?_, ?_⟩).smul (unitAction2 T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact inv_eq_calculus_inv hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem mul_pow_shift (hp : p ≠ 0) (e : ℕ) (F : (ofL2Function (H₁.mul ((p : ℝ) ^ e))).PrimeFiltrationFamily p D c y) :
    (ofL2Function H₁).PrimeFiltrationFamily p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : CountablyValued fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [ofL2_calc _ hs] at g
  rw [ofL2_calc _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem of_binomial_eigen (p : ℕ) [Fact p.Prime] [CharP K p] {N : GradingRep M} {y : M.F}
    (h : ∀ j i : ℕ, IsEigen (N.subst_computed_inputs fun a => binomialSequence K (-1) (-1) i (scaledFloor p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.PrimeFiltrationFamily p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ reduce2 p D from funext fun a => (periodic_apply_reduction hper a).symm]
  refine eigen_comp_of_measurable_generated (S := periodicFloorFunctions K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicFloorFunctions_mul hp.ne_zero D)
    ?_ ?_ (measurable_reduction_generated hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (simple_scaledFloor _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, hCoSpec⟩ := periodic_eq_sum_binomialSequence p k hg
  refine (simple_and_eigen_of_mem_span
    (S := {F | ∃ i < p ^ k, F = fun a => binomialSequence K (-1) (-1) i (scaledFloor p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (simple_scaledFloor _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ scaledFloor p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => binomialSequence K (-1) (-1) i (scaledFloor p (D + k) a) from funext fun a => by simp [hCoSpec]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def PrimeEventualFamily (N : GradingRep M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.PrimeFiltrationFamily p D c (y D i)
namespace PrimeEventualFamily
variable {N N' : GradingRep M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem of_cancels (h : ∀ D i, N.CancelsOnSteps (y D i)) : PrimeEventualFamily N p y := ⟨0, .of_forall fun D i =>
    GradingRep.PrimeFiltrationFamily.of_cancels (h D i)⟩
theorem neg2 (h : PrimeEventualFamily N p y) : PrimeEventualFamily N.neg2 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).neg2
theorem box (h : PrimeEventualFamily N p y) (h' : PrimeEventualFamily N p y') : PrimeEventualFamily N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem of_packed_stages (h : PrimeEventualFamily N p y) (h' : UniformGeometricApprox p y y') : PrimeEventualFamily N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).controlled_approx_of_same_point (hD.2 i)⟩
theorem scaleParameter (h : PrimeEventualFamily N p y) {u : ℕ → ι → (Compatibility M)ˣ} (hu : ∀ D i, N.commutesWithCalc (u D i).1) :
    PrimeEventualFamily N p fun D i => unitAction2 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).scaleParameter (hu D i)
theorem comp (h : PrimeEventualFamily N p y) (f : ℕ → ι' → ι) : PrimeEventualFamily N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_finite_fibers2 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, PrimeEventualFamily N p fun D (i : {i // f i = j}) => y D i) : PrimeEventualFamily N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end PrimeEventualFamily

end AuxiliaryTheory.CoordinateModels
