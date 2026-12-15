/- Reading edition
Develops closure properties of eigen-type bounds for functions periodic under shifts by
p^(−D), covering negation, box sums, unit scaling, transport along dimension-preserving
maps, and an eventual version indexed by depth.
-/

module

public import P.CoordinateModels.F.FunctionalCalculusForGradings
public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
import P.CoordinateModels.P.PeriodicFloorGenerators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates PeriodicFunctionalCalculus
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {X : Type} [MeasurableSpace X]

def ApproxPrimeShift {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem ApproxPrimeShift.apply_decomp_eq {β : Type} {p D : ℕ} {f : ℝ → β} (hf : ApproxPrimeShift p D f) (a : ℝ) : f (reduce2 p D a) = f a :=
  periodic_apply_reduction hf a

def GradingRep.PrimeFiltrationFamily (N : GradingRep M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, CountablyValued f → ApproxPrimeShift p D f → IsEigen (N.subst_computed_inputs f) y y (c / (p : ℝ) ^ D)

namespace GradingRep.PrimeFiltrationFamily
variable {N N' : GradingRep M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem of_cancels (h : N.CancelsOnSteps y) : N.PrimeFiltrationFamily p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact IsEigen.of_stab fun a => stab_diagonal (h a) f
theorem mono (h : N.PrimeFiltrationFamily p D c y) (hc : c ≤ c') : N.PrimeFiltrationFamily p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem neg2 (h : N.PrimeFiltrationFamily p D c y) : N.neg2.PrimeFiltrationFamily p D c y := fun f hf hp => by
  rw [neg_calc]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.PrimeFiltrationFamily p D c y) (h' : N.PrimeFiltrationFamily p D c' y') : N.PrimeFiltrationFamily p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem controlled_approx_of_same_point (h : N.PrimeFiltrationFamily p D c y) (h' : ControlledApprox y y' (c' / (p : ℝ) ^ D)) : N.PrimeFiltrationFamily p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).trans_approx_left h'.symm).trans_approx_right h').mono (le_of_eq (by ring))
theorem scaleParameter (h : N.PrimeFiltrationFamily p D c y) {u : (Compatibility M)ˣ} (hu : N.commutesWithCalc u.1) : N.PrimeFiltrationFamily p D c (unitAction2 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem map_iff2 {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) : (N.map h).PrimeFiltrationFamily p D c (mapFilt h y) ↔ N.PrimeFiltrationFamily p D c y := by
  simp only [GradingRep.PrimeFiltrationFamily, ← map_calc, eigen_mapFilt_iff]
theorem field_point_ext_of_base_change (hy : N'.CancelsOnSteps y) (h₁ : N'.CancelsOnSteps N.up) (h₂ : N'.CancelsOnSteps N.down2) (h : N.PrimeFiltrationFamily p D c (y ⊞₂ N'.up)) :
    N.PrimeFiltrationFamily p D c y :=
  fun f hf hp => (h f hf hp).field_point_ext_of_base_change N'.of_equiv2 hy hy (commutesWithCalc_iff.1 (commutesWithCalc_of_cancels h₁ h₂ f)).2
end GradingRep.PrimeFiltrationFamily

section Cell
variable {C : MeasureLattice X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : IsL2Measurable C h₁) (H₂ : IsL2Measurable C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem IsL2Measurable.add : IsL2Measurable C (h₁ + h₂) := ⟨H₁.measurable_coe_real.add H₂.measurable_coe_real, H₁.mem.add H₂.mem⟩
include H₁ in
theorem IsL2Measurable.mul (a : ℝ) : IsL2Measurable C fun x => a * h₁ x := ⟨H₁.measurable_coe_real.const_mul a, H₁.mem.const_mul a⟩
theorem eigen_comp_pair (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y) {φ : ℝ × ℝ → K} (hφ : CountablyValued φ)
    (p₁ : ∀ b, ApproxPrimeShift p D fun a => φ (a, b)) (p₂ : ∀ a, ApproxPrimeShift p D fun b => φ (a, b)) :
    IsEigen (funCalc C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (CountablyValued f ∧ ApproxPrimeShift p D f) ∧ (CountablyValued g ∧ ApproxPrimeShift p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : CountablyValued (1 : ℝ → K) ∧ ApproxPrimeShift p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, CountablyValued f ∧ ApproxPrimeShift p D f → CountablyValued g ∧ ApproxPrimeShift p D g → CountablyValued (f * g) ∧ ApproxPrimeShift p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      CountablyValued (T.indicator (1 : ℝ → K) ∘ reduce2 p D) ∧ ApproxPrimeShift p D (T.indicator (1 : ℝ → K) ∘ reduce2 p D) :=
    fun T hT => ⟨(CountablyValued.indicator3 hT).comp (measurable_periodicReduction p D),
      fun a => congrArg (T.indicator 1) (periodic_periodicReduction p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (reduce2 p D (h₁ x), reduce2 p D (h₂ x)) :=
    funext fun x => (((p₁ _).apply_decomp_eq _).trans ((p₂ _).apply_decomp_eq _)).symm
  rw [e]
  refine eigen_comp_of_measurable_generated (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.measurable_coe_real).map₂ (hg.1.comp H₂.measurable_coe_real) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [funCalc_mul (hf.1.comp H₁.measurable_coe_real) (hg.1.comp H₂.measurable_coe_real), ← ofL2_calc H₁ hf.1, ← ofL2_calc H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (indicatorSpanSets S)) (measurable_of_preimage_indicators fun T hT => ?_)
      (measurable_of_preimage_indicators fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem add_of_families (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y) : (ofL2Function (H₁.add H₂)).PrimeFiltrationFamily p D (c + c') y := by
  intro f hf hp
  rw [ofL2_calc _ hf]
  have hφ : CountablyValued fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, ApproxPrimeShift p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, ApproxPrimeShift p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := eigen_comp_pair H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem tor_add_approx (hp : p ≠ 0) (F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y) (F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c' y) (t : Kˣ) :
    ControlledApprox (unitAction2 ((ofL2Function (H₁.add H₂)).tor p D t) • y) (unitAction2 ((ofL2Function H₁).tor p D t * (ofL2Function H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (scaledFloor p D (q.1 + q.2) - scaledFloor p D q.1 - scaledFloor p D q.2)
  have hψ : CountablyValued ψ := (CountablyValued.of_measurable_int ((((measurable_scaledFloor p D).comp measurable_add).sub
    ((measurable_scaledFloor p D).comp measurable_fst)).sub ((measurable_scaledFloor p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, ApproxPrimeShift p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, scaledFloor_add_step hq, scaledFloor_add_step hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, ApproxPrimeShift p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, scaledFloor_add_step hq, scaledFloor_add_step hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => eigen_comp_pair H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : CountablyValued fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.measurable_coe_real.prodMk H₂.measurable_coe_real)
  have tor : CountablyValued fun a => (t : K) ^ scaledFloor p D a := (simple_scaledFloor p D).map ((t : K) ^ ·)
  set T := (ofL2Function H₁).tor p D t * (ofL2Function H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (ofL2Function (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = funCalc C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [GradingRep.tor_val]
    rw [ofL2_calc _ tor, ofL2_calc _ tor, ofL2_calc _ tor, ← funCalc_mul (tor.comp H₁.measurable_coe_real) (tor.comp H₂.measurable_coe_real),
      ← funCalc_mul (by exact (tor.comp H₁.measurable_coe_real).map₂ (tor.comp H₂.measurable_coe_real) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine ControlledApprox.smul _ (approx_unitAction_iff.2 ?_)
  rw [inv_eq_calculus_inv hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem mul_pow_shift (hp : p ≠ 0) (e : ℕ) (F : (ofL2Function (H₁.mul ((p : ℝ) ^ e))).PrimeFiltrationFamily p D c y) :
    (ofL2Function H₁).PrimeFiltrationFamily p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : CountablyValued (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [ofL2_calc _ hg, e₁] at h
  rw [ofL2_calc _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem of_binomial_eigen (p : ℕ) [Fact p.Prime] [CharP K p] {N : GradingRep M} {y : M.F}
    (h : ∀ j i : ℕ, IsEigen (N.subst_computed_inputs fun a => binomialSequence K (-1) (-1) i (scaledFloor p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.PrimeFiltrationFamily p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), CountablyValued (g ∘ scaledFloor p j) := fun j g => (simple_scaledFloor p j).map g
  rw [show f = f ∘ reduce2 p D from funext fun a => (hper.apply_decomp_eq a).symm]
  refine eigen_comp_of_measurable_generated (S := periodicFloorFunctions K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicFloorFunctions_mul (by omega) D) ?_ ?_
    (measurable_reduction_generated hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = binomialSequence K (-1) (-1) i ∘ scaledFloor p (D + k)}
  refine (simple_and_eigen_of_mem_span (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, hExpansion⟩ := periodic_eq_sum_binomialSequence p k hg
    have e : g ∘ scaledFloor p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • binomialSequence K (-1) (-1) i ∘ scaledFloor p (D + k) :=
      funext fun a => by simp [hExpansion]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def PrimeEventualFamily (N : GradingRep M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.PrimeFiltrationFamily p D c (y D i)
namespace PrimeEventualFamily
variable {N N' : GradingRep M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem of_cancels (h : ∀ D i, N.CancelsOnSteps (y D i)) : PrimeEventualFamily N p y :=
  ⟨0, .of_forall fun D i => .of_cancels (h D i)⟩
theorem neg2 (h : PrimeEventualFamily N p y) : PrimeEventualFamily N.neg2 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).neg2
theorem box (h : PrimeEventualFamily N p y) (h' : PrimeEventualFamily N p y') : PrimeEventualFamily N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem of_packed_stages (h : PrimeEventualFamily N p y) (h' : UniformGeometricApprox p y y') : PrimeEventualFamily N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).controlled_approx_of_same_point (hD.2 i)⟩
theorem scaleParameter (h : PrimeEventualFamily N p y) {u : ℕ → ι → (Compatibility M)ˣ} (hu : ∀ D i, N.commutesWithCalc (u D i).1) :
    PrimeEventualFamily N p fun D i => unitAction2 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).scaleParameter (hu D i)
theorem comp (h : PrimeEventualFamily N p y) (f : ℕ → ι' → ι) : PrimeEventualFamily N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_finite_fibers2 {J : Type} [Finite J] (f : ι → J) (h : ∀ j, PrimeEventualFamily N p fun D (i : {i // f i = j}) => y D i) :
    PrimeEventualFamily N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end PrimeEventualFamily

end AuxiliaryTheory.CoordinateModels
