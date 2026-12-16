/- Reading edition
Develops definability of predicates via finitely many functions from a subalgebra,
integrality-preserving linear maps, and structures packaging analytic theta charts over
boxes in period and Hermitian coordinates.
-/

import P.PureShimura.C.CountingThroughAnalyticArcs

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix Complex Filter Topology PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections MvPolynomial
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.Count2 (expMap ratio_scalar_descends Germ GermCountingHypothesis)
open PureShimura2.N.HeightCounting (polynomialFunctions2 point2)
open PureShimura2.N.HolomorphicSliceChart (logHeight2)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def SubringCounting (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem SubringCounting.embedInterval {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, SubringCounting ε H Res (𝔊 i)) {targetSet2 : Set (A × W)}
    (hc : ∀ p ∈ targetSet2, ∃ i, p ∈ 𝔊 i) : SubringCounting ε H Res targetSet2 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem polynomial_comp_mem (h : HasPolynomialCoordinates 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem linearMap_comp_mem [Fintype σ] (h : HasPolynomialCoordinates 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : HasPolynomialCoordinates 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.padded_tensor_map_iff fun i => A fun j => if i = j then 1 else 0
theorem coord_mem_polynomialFunctions (i : σ) : (fun x => x i) ∈ polynomialFunctions2 σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def ProductDatumExists (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), HasPolynomialCoordinates 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem ProductDatumExists.conj2 {Q Q' : X → Prop} (h : ProductDatumExists 𝓡 Q) (h' : ProductDatumExists 𝓡 Q') : ProductDatumExists 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem matrix_eq_zero_definable [Fintype κ] {A : X → Matrix κ κ ℂ} (h : BoundedEntries 𝓡 A) : ProductDatumExists 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem cancels_condition_definable {D : Datum2} {v : X → SquareMatrix D.n ℂ} (h : BoundedEntries 𝓡 v) (x₀ : Vec2 D.n ℝ) : ProductDatumExists 𝓡 fun x => D.PreservesPeriodFlag (v x) x₀ :=
  (matrix_eq_zero_definable (((BoundedEntries.const _).mul h).mul (BoundedEntries.const _))).conj2 (matrix_eq_zero_definable (((BoundedEntries.const _).mul h).mul (BoundedEntries.const _)))
theorem inverse_entries_mem {D : Datum2} {v : X → SquareMatrix D.n ℂ} (h : BoundedEntries 𝓡 v) : BoundedEntries 𝓡 fun x => logHeight2 (v x) := ((BoundedEntries.const _).mul h.translateWitt).mul (BoundedEntries.const _)
end

variable {K : ℕ} {κ : Type}
def IsIntegerValued (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def preservesIntegerVectors (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, IsIntegerValued ζ → IsIntegerValued (A ζ)
def intMatrixLinearMap (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem intMatrixLinearMap_apply (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : intMatrixLinearMap A s = ratio_scalar_descends A s := rfl
theorem intMatrixLinearMap_preservesIntegers (A : κ → Fin K → ℤ) : preservesIntegerVectors (intMatrixLinearMap A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem single_isIntegerVector (j : Fin K) : IsIntegerValued (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem exists_germ_of_card_gt (h0 : GermCountingHypothesis) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (hAnalytic2 : ∀ q ∈ closure (expMap '' 𝔉), HasPolynomialCoordinates (analyticAtSubalgebra q) F) {UniformPowerComparison : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : ProductDatumExists (polynomialFunctions2 (ι ⊕ Fin K)) fun x => UniformPowerComparison (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (expMap p)) (f k) = 0) ∧ UniformPowerComparison (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, preservesIntegerVectors A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → UniformPowerComparison (fun e => v p' e) ζ → UniformPowerComparison (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, UniformPowerComparison (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (expMap ζ)) (f k) = 0) ∧ UniformPowerComparison d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : UniformPowerComparison = Siegel2.Count2.IsTranslationBound R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (hAnalytic2 q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (expMap ζ)) (f k) = 0) ↔ Siegel2.Count2.DefiningMatrices (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, hAProp⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (single_isIntegerVector j) k)
  obtain rfl : A = intMatrixLinearMap B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [intMatrixLinearMap] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (hAProp p hp h)⟩

structure ThetaChartData {G : ℕ} {α : Type} (θ : CoordinateFamily G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] CoordinateFamily G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, IsIntegerValued ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preservesIntegerVectors A
  hyPolar : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, NonzeroScalarProportional (F (expMap ζ)) (θ (Λ ζ))
  hAnalytic2 : ∀ q ∈ closure (expMap '' 𝔉), HasPolynomialCoordinates (analyticAtSubalgebra q) F
def HasThetaParametrization {G : ℕ} {α : Type} (θ : CoordinateFamily G → α → ℂ) (𝔊 : Set (CoordinateFamily G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  ThetaChartData (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure DomainChartData {D : Datum2} {α : Type} (θ : Vec2 D.n ℝ → α → ℂ) (x₀ : Vec2 D.n ℝ) (G : (Fin K → ℂ) → SquareMatrix D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] Vec2 D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : preservesIntegerVectors Z ∧ preservesIntegerVectors A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, HasPolynomialCoordinates 𝓡 ζ → BoundedEntries 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, isAutomorphismMatrix D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • permutationTags (point2 (G ζ) x₀)‖ ≤ c ∧ movesTo D (G ζ) x₀ (point2 (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (movesTo D (G ζ) x₀ (point2 (G p) x₀) → ζ = p) ∧ ∀ y, movesTo D (G ζ) x₀ y → NonzeroScalarProportional (F (expMap ζ)) (θ y)
  hAnalytic2 : ∀ q ∈ closure (expMap '' 𝔉), HasPolynomialCoordinates (analyticAtSubalgebra q) F
def IsProductDecomp {D : Datum2} {α : Type} (θ : Vec2 D.n ℝ → α → ℂ) (𝔊 : Set (Vec2 D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, DomainChartData (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => point2 (G ζ) x₀) '' 𝔉
end MixedShimura3.N
