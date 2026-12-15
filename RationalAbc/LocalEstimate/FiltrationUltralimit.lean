import RationalAbc.LocalEstimate.LimitOperations

/-!
# The ultralimit of a filtration family

For uniformly truncatable families take the left limit of the classes
of the steps. Return zero otherwise. This convention makes the function
total. In particular, eventual equality gives equal outputs even when
neither family has uniformly small tails.

P.M33755 lines 16–17 and 45–50 reuse UniformTails and the lemmas
of_approximation, of_same_law and of_constant_law from P.M37829.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems
universe u
open FiltrationLimits
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)]
  {N : Type u} [CompleteValuedLattice N]

-- Project 11 · P.M33755 · lines 43–44
theorem FiltrationLimits.UniformTails.of_fixed_cutoff {x : ∀ i, LatticeFiltration (L i)}
    (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : UniformTails 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩

namespace CompleteValuedLattice.Ultraproduct

-- Project 11 · P.M33755 · lines 19–29
variable (U : CompleteValuedLattice.Ultraproduct 𝒰 L N)
theorem valid_ultralimit {x : ∀ i, LatticeFiltration (L i)} (h : UniformTails 𝒰 x) :
    IsFiltration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := FiltrationLimits.isFiltration_limitStep U h
open Classical in
def ultralimit (x : ∀ i, LatticeFiltration (L i)) : LatticeFiltration N :=
  if h : UniformTails 𝒰 x then LatticeFiltration.ofLaws (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.valid_ultralimit h) else 0
variable {x y : ∀ i, LatticeFiltration (L i)}
theorem step_ultralimit (h : UniformTails 𝒰 x) (a : ℝ) : (U.ultralimit x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [ultralimit, dite_eq_left h]
private theorem isLimit_ultralimit (h : UniformTails 𝒰 x) : FiltrationLimits.IsLimit U x (U.ultralimit x) := ⟨h, U.step_ultralimit h⟩
private theorem ultralimit_eq {z : LatticeFiltration N} (h : FiltrationLimits.IsLimit U x z) : UniformTails 𝒰 x ∧ U.ultralimit x = z := ⟨h.tails, (U.isLimit_ultralimit h.tails).unique h⟩

-- Project 11 · P.M33755 · lines 30–42
theorem ultralimit_congr (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.ultralimit x = U.ultralimit y := by
  by_cases hx : UniformTails 𝒰 x
  · exact (U.ultralimit_eq ((U.isLimit_ultralimit hx).congr h)).2.symm
  · have hy : ¬ UniformTails 𝒰 y := fun hy => hx (FiltrationLimits.UniformTails.congr hy (h.mono fun _ e => e.symm))
    rw [ultralimit, ultralimit, dite_eq_right hx, dite_eq_right hy]
theorem tendsto_inner (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) :
    Tendsto (fun i => coneInner (x i) (y i)) 𝒰 (𝓝 (coneInner (U.ultralimit x) (U.ultralimit y))) := (U.isLimit_ultralimit hx).tendsto_inner (U.isLimit_ultralimit hy)
theorem tendsto_dist (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.ultralimit x) (U.ultralimit y))) := (U.isLimit_ultralimit hx).tendsto_dist (U.isLimit_ultralimit hy)
theorem tendsto_norm (hx : UniformTails 𝒰 x) : Tendsto (fun i => coneNorm (x i)) 𝒰 (𝓝 (coneNorm (U.ultralimit x))) :=
  (U.isLimit_ultralimit hx).tendsto_norm
theorem tendsto_firstMoment (hx : UniformTails 𝒰 x) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 (U.ultralimit x).firstMoment) :=
  (U.isLimit_ultralimit hx).tendsto_firstMoment

-- Project 11 · P.M33755 · lines 51–65
theorem ultralimit_box (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) :
    UniformTails 𝒰 (fun i => x i ⊞₂ y i) ∧ U.ultralimit (fun i => x i ⊞₂ y i) = U.ultralimit x ⊞₂ U.ultralimit y :=
  U.ultralimit_eq ((U.isLimit_ultralimit hx).box (U.isLimit_ultralimit hy))
theorem ultralimit_smul (hx : UniformTails 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    UniformTails 𝒰 (fun i => t i • x i) ∧ U.ultralimit (fun i => t i • x i) = τ • U.ultralimit x := U.ultralimit_eq ((U.isLimit_ultralimit hx).smul ht)
theorem ultralimit_translate (hx : UniformTails 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    UniformTails 𝒰 (fun i => (x i).translate (c i)) ∧
      U.ultralimit (fun i => (x i).translate (c i)) = (U.ultralimit x).translate γ := U.ultralimit_eq ((U.isLimit_ultralimit hx).translate hc)
theorem ultralimit_indicator (S : ∀ i, L i) :
    UniformTails 𝒰 (fun i => LatticeFiltration.indicatorFiltration (S i)) ∧ U.ultralimit (fun i => LatticeFiltration.indicatorFiltration (S i)) = LatticeFiltration.indicatorFiltration (U.cls S) :=
  U.ultralimit_eq (.indicator U S)
theorem ultralimit_const (c : ℝ) : UniformTails 𝒰 (fun i => (LatticeFiltration.const c : LatticeFiltration (L i))) ∧
    U.ultralimit (fun _ => LatticeFiltration.const c) = LatticeFiltration.const c := U.ultralimit_eq (.const U c)
theorem ultralimit_truncate (hx : UniformTails 𝒰 x) (A : ℝ≥0) : U.ultralimit (fun i => (x i).truncate A) = (U.ultralimit x).truncate A :=
  (U.ultralimit_eq ((U.isLimit_ultralimit hx).truncate A)).2

-- Project 11 · P.M33755 · lines 66–75
theorem ultralimit_map {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.Ultraproduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hv : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : UniformTails 𝒰 x) : LatticeFiltration.mapPreserving F hV hT (U.ultralimit x) = U'.ultralimit fun i => LatticeFiltration.mapPreserving (f i) (hv i) (ht i) (x i) :=
  (U'.ultralimit_eq ((U.isLimit_ultralimit hx).mapPreserving U' f hv ht F hV hT hF)).2.symm
theorem ultralimit_diagonal {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (hv : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : LatticeFiltration L₀) :
    LatticeFiltration.mapPreserving F hV hT z = U.ultralimit fun i => LatticeFiltration.mapPreserving (f i) (hv i) (ht i) z :=
  (U.ultralimit_eq (.diagonal f hv ht F hV hT hF z)).2.symm

-- Project 11 · P.M33755 · lines 76–83. This repackages U.ultralimit. The source bound _h is unused.
theorem exists_filtration_limit (C : ℝ) (_h : ∀ i, totalValue (L i) ≤ C) : ∃ lim : (∀ i, LatticeFiltration (L i)) → LatticeFiltration N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε) →
      coneInner (lim x) (lim y) = realUltralimit 𝒰 (fun i => coneInner (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.ultralimit, fun x y h => ?_⟩
  have hx : UniformTails 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : UniformTails 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(realUltralimit_eq (U.tendsto_inner hx hy)).symm, (U.ultralimit_box hx hy).2, U.step_ultralimit hx⟩

end CompleteValuedLattice.Ultraproduct
end RationalAbcReading.LocalGeometry.LinearSystems
