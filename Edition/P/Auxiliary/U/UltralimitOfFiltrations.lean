/- Reading edition
Defines uniform approximability along an ultrafilter and the ultralimit of filtrations,
proving continuity of pairings, distances and moments together with compatibility with
sums, scaling, translation, truncation and lattice maps.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.U.UltraproductFiltrationLimitClosure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

open MetricCone
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u}
  [CompleteValuedLattice N]
def Filtration2.uniformlyApproximableAlong (𝒰 : Ultrafilter I) (x : ∀ i, Filtration2 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε
namespace CompleteValuedLattice.UltraLimit
variable (U : CompleteValuedLattice.UltraLimit 𝒰 L N)
theorem isFiltration_iInf_cls_step {x : ∀ i, Filtration2 (L i)} (h : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    IsFiltration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  Ultralimit3.isFiltration_leftLimitStep U h
open Classical in
def ultralimitFiltration (x : ∀ i, Filtration2 (L i)) : Filtration2 N :=
  if h : Filtration2.uniformlyApproximableAlong 𝒰 x then
    Filtration2.of_dist_le2 (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.isFiltration_iInf_cls_step h)
  else 0
variable {x y : ∀ i, Filtration2 (L i)}
theorem ultraproduct_step (h : Filtration2.uniformlyApproximableAlong 𝒰 x) (a : ℝ) :
    (U.ultralimitFiltration x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [ultralimitFiltration, dif_pos h]
private theorem isUltraproductFiltration_limit (h : Filtration2.uniformlyApproximableAlong 𝒰 x) : Ultralimit3.isUltraproductFiltration U x (U.ultralimitFiltration x) :=
  ⟨h, U.ultraproduct_step h⟩
private theorem approximable_and_limit_eq {z : Filtration2 N} (h : Ultralimit3.isUltraproductFiltration U x z) :
    Filtration2.uniformlyApproximableAlong 𝒰 x ∧ U.ultralimitFiltration x = z :=
  ⟨h.uniformlyApproximable, (U.isUltraproductFiltration_limit h.uniformlyApproximable).unique2 h⟩
theorem ultraproduct_congr (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.ultralimitFiltration x = U.ultralimitFiltration y := by
  by_cases hx : Filtration2.uniformlyApproximableAlong 𝒰 x
  · exact (U.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).congr h)).2.symm
  · have hy : ¬Filtration2.uniformlyApproximableAlong 𝒰 y := fun hy => hx (Ultralimit3.uniformlyApproximableAlong.congr hy (h.mono fun _ => Eq.symm))
    rw [ultralimitFiltration, ultralimitFiltration, dif_neg hx, dif_neg hy]
theorem tendsto_scaled_inner (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) :
    Tendsto (fun i => pairing2 (x i) (y i)) 𝒰 (𝓝 (pairing2 (U.ultralimitFiltration x) (U.ultralimitFiltration y))) :=
  (U.isUltraproductFiltration_limit hx).tendsto_scaled_inner (U.isUltraproductFiltration_limit hy)
theorem tendsto_dist_ultraproduct (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.ultralimitFiltration x) (U.ultralimitFiltration y))) :=
  (U.isUltraproductFiltration_limit hx).tendsto_dist_ultraproduct (U.isUltraproductFiltration_limit hy)
theorem tendsto_scaled_norm (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    Tendsto (fun i => norm2 (x i)) 𝒰 (𝓝 (norm2 (U.ultralimitFiltration x))) :=
  (U.isUltraproductFiltration_limit hx).tendsto_scaled_norm
theorem tendsto_degree_ultraproduct (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : Tendsto (fun i => (x i).mean2) 𝒰 (𝓝 (U.ultralimitFiltration x).mean2) :=
  (U.isUltraproductFiltration_limit hx).tendsto_degree_ultraproduct
theorem _root_.AuxiliaryTheory.Filtration2.uniformlyApproximableAlong.of_eventually_truncate_eq (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate2 A = x i) : Filtration2.uniformlyApproximableAlong 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.AuxiliaryTheory.Filtration2.uniformlyApproximableAlong.of_uniform_approx
    (h : ∀ ε > 0, ∃ y, Filtration2.uniformlyApproximableAlong 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    Filtration2.uniformlyApproximableAlong 𝒰 x :=
  Ultralimit3.uniformlyApproximableAlong.of_uniform_approx h
theorem _root_.AuxiliaryTheory.Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Filtration2 (L' i)}
    (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).extendedGroupLaw = (x i).extendedGroupLaw) : Filtration2.uniformlyApproximableAlong 𝒰 x' :=
  Ultralimit3.uniformlyApproximableAlong.of_eventually_measure_eq hx h
theorem _root_.AuxiliaryTheory.Filtration2.uniformlyApproximableAlong.of_eventually_const_measure {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).extendedGroupLaw = μ) : Filtration2.uniformlyApproximableAlong 𝒰 x :=
  Ultralimit3.uniformlyApproximableAlong.of_eventually_const_measure h
theorem ultraproduct_boxplus (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (hy : Filtration2.uniformlyApproximableAlong 𝒰 y) :
    Filtration2.uniformlyApproximableAlong 𝒰 (fun i => x i ⊞₂ y i) ∧ U.ultralimitFiltration (fun i => x i ⊞₂ y i) = U.ultralimitFiltration x ⊞₂ U.ultralimitFiltration y :=
  U.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).box (U.isUltraproductFiltration_limit hy))
theorem ultraproduct_smul (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    Filtration2.uniformlyApproximableAlong 𝒰 (fun i => t i • x i) ∧ U.ultralimitFiltration (fun i => t i • x i) = τ • U.ultralimitFiltration x :=
  U.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).smul ht)
theorem ultraproduct_translate (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    Filtration2.uniformlyApproximableAlong 𝒰 (fun i => (x i).translate2 (c i)) ∧
      U.ultralimitFiltration (fun i => (x i).translate2 (c i)) = (U.ultralimitFiltration x).translate2 γ :=
  U.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).translate2 hc)
theorem ultraproduct_boolIndicator (S : ∀ i, L i) :
    Filtration2.uniformlyApproximableAlong 𝒰 (fun i => Filtration2.indicator2 (S i)) ∧ U.ultralimitFiltration (fun i => Filtration2.indicator2 (S i)) = Filtration2.indicator2 (U.cls S) :=
  U.approximable_and_limit_eq (Ultralimit3.isUltraproductFiltration.indicator2 U S)
theorem ultraproduct_const (c : ℝ) : Filtration2.uniformlyApproximableAlong 𝒰 (fun i => (Filtration2.const c : Filtration2 (L i))) ∧
    U.ultralimitFiltration (fun _ => Filtration2.const c) = Filtration2.const c :=
  U.approximable_and_limit_eq (Ultralimit3.isUltraproductFiltration.const U c)
theorem ultraproduct_truncate (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (A : ℝ≥0) :
    U.ultralimitFiltration (fun i => (x i).truncate2 A) = (U.ultralimitFiltration x).truncate2 A :=
  (U.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).truncate2 A)).2
theorem map_ultraproduct {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraLimit 𝒰 L' N') (f : ∀ i, L i →o L' i) (hWitness : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    Filtration2.map2 F hV hT (U.ultralimitFiltration x) = U'.ultralimitFiltration fun i => Filtration2.map2 (f i) (hWitness i) (ht i) (x i) :=
  (U'.approximable_and_limit_eq ((U.isUltraproductFiltration_limit hx).map2 U' f hWitness ht F hV hT hF)).2.symm
theorem map_eq_ultraproduct_of_fixed {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (hWitness : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Filtration2 L₀) :
    Filtration2.map2 F hV hT z = U.ultralimitFiltration fun i => Filtration2.map2 (f i) (hWitness i) (ht i) z :=
  (U.approximable_and_limit_eq (Ultralimit3.isUltraproductFiltration.map_of_pointwise_ultraproduct f hWitness ht F hV hT hF z)).2.symm
theorem exists_filtration_ultralimit (C : ℝ) (_h : ∀ i, mass2 (L i) ≤ C) : ∃ lim : (∀ i, Filtration2 (L i)) → Filtration2 N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).truncate2 A) ≤ ε ∧ dist (y i) ((y i).truncate2 A) ≤ ε) →
      pairing2 (lim x) (lim y) = exists_ultrafilter_limit 𝒰 (fun i => pairing2 (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.ultralimitFiltration, fun x y h => ?_⟩
  have hx : Filtration2.uniformlyApproximableAlong 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : Filtration2.uniformlyApproximableAlong 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(ultrafilterLimit_eq_of_tendsto (U.tendsto_scaled_inner hx hy)).symm, (U.ultraproduct_boxplus hx hy).2, U.ultraproduct_step hx⟩
end CompleteValuedLattice.UltraLimit

end AuxiliaryTheory
