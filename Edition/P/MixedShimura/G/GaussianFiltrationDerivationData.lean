/- Reading edition
Packages coordinate embeddings, germ-valued fields, and derivations into a filtration data
structure, proving that derivations act on padded monomials through logarithmic
derivatives and preserve generated fields.
-/

import P.MixedShimura.M.MinorDeterminantBoundsAndGermHeights
import P.MixedShimura.D.DerivationsOnFieldExtensions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def thetaPolynomialInputs {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem embedding_forall_of_components {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (thetaPolynomialInputs ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem map_embedding_eq {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (thetaPolynomialInputs ζ u p q i)) = thetaPolynomialInputs (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem SubFamily.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    SubFamily v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact SubFamily.one2 (Classical.arbitrary C) a c h0

structure GaussianFiltrationData (S : UltraHeightData) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → IsRealValued S
  l : X → IsRealValued S
  e : X → O → ℤ
  c₀ : O → C
  ζ : IsRealValued S
  u : C → IsRealValued S
  A : O → C → C → IsRealValued S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  isGood : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace GaussianFiltrationData
variable {S : UltraHeightData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : GaussianFiltrationData S O C X)
abbrev BaseDerivation := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => weightGapBound S (D.x p.1 p.2)) fun χ => weightGapBound S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def weighted_monomial (χ : X) (c : O → C) : IsRealValued S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def SampleDomain (δ : D.BaseDerivation) (o : O) (b : C) : S.G := ∑ c, weightGapBound S (D.A o b c) * δ (weightGapBound S (D.x o c))
def evalCorrectionPolynomial (δ : D.BaseDerivation) (o : O) (c : C) : S.G :=
  aeval (thetaPolynomialInputs (weightGapBound S D.ζ) (fun e => weightGapBound S (D.u e)) (D.SampleDomain δ o) fun c' => weightGapBound S (D.x o c' / D.x o c)) (D.W c)
def germ_log_derivative (δ : D.BaseDerivation) (a : IsRealValued S) : S.G := (weightGapBound S a)⁻¹ * δ (weightGapBound S a)
def correctedLogDerivative (δ : D.BaseDerivation) (χ : X) : S.G := δ (D.germ_log_derivative δ (D.l χ)) - ∑ o, D.e χ o * D.evalCorrectionPolynomial δ o (D.c₀ o)
structure withinBounds : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (weightGapBound S x) → weightGapBound S x ∈ D.k₀
  hundred_le_lam : ∀ a ∈ D.K, a ∈ S.CoordPolynomial
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  lNe : ∀ χ m, D.l χ m ≠ 0
  constantLift : weightGapBound S D.ζ ∈ D.k₀ ∧ ∀ c, weightGapBound S (D.u c) ∈ D.k₀
  wt : (∀ m, @LaurentPoly (S.k m) (S.binaryEquiv m) (D.isGood m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  hFirstCond : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.BaseDerivation) o c, δ (weightGapBound S (D.x o c)) = ∑ b, 𝒟 o c b * D.SampleDomain δ o b
  hSum8 : ∀ δ : D.BaseDerivation, (∀ o b, δ (D.SampleDomain δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.germ_log_derivative δ (D.x o c)) = D.evalCorrectionPolynomial δ o c - D.evalCorrectionPolynomial δ o (D.c₀ o)
  lift14 : ∀ (δ : D.BaseDerivation) o (ω : C → IsRealValued S) (d : C → C → IsRealValued S), (∀ b, weightGapBound S (ω b) = D.SampleDomain δ o b) →
    (∀ c c', weightGapBound S (d c c') = δ (weightGapBound S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  uniformBound : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, QuasiUltrametricBound v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.isGood m V → v (D.weighted_monomial χ c m) = 1
abbrev GeneratorIndex (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def weightedColumnBlocks {Φ : Type} (φ : Φ → IsRealValued S) : GeneratorIndex O C X Φ → IsRealValued S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.weighted_monomial p.1 p.2) φ)
def IsAdmissibleDerivativeRow {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : GeneratorIndex O C X Φ → k)
    (d : Fin ρ → GeneratorIndex O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem derivation_eq_zero_of_mem_base_field (δ : D.BaseDerivation) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem interpolationSum (δ : D.BaseDerivation) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem rat_algebra_map_mem_base_field (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem coe_padded_tensor_map (χ : X) (c : O → C) : weightGapBound S (D.weighted_monomial χ c) = weightGapBound S (D.l χ) * ∏ o, weightGapBound S (D.x o (c o)) ^ D.e χ o := by
  simp only [weighted_monomial, map_mul, map_prod, toGerm_zpow]
theorem gen_mem_field (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem extended_generator_mem_field {Φ : Type} {φ : Φ → IsRealValued S} (h : ∀ f, weightGapBound S (φ f) ∈ D.K) (j) : weightGapBound S (D.weightedColumnBlocks φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (toGerm_div _ _).symm ▸ div_mem (gen_mem_field (.inl (o, c'))) (gen_mem_field (.inl (o, c)))
  · exact (coe_padded_tensor_map χ c).symm ▸ mul_mem (gen_mem_field (.inr χ)) (prod_mem fun o _ => zpow_mem (gen_mem_field (.inl (o, c o))) _)
  · exact h f
theorem withinBounds.padded_tensor_map_base_eq (hD : D.withinBounds) (χ : X) : D.weighted_monomial χ D.c₀ = D.l χ := by simp [weighted_monomial, hD.one]
theorem withinBounds.rep (hD : D.withinBounds) {a : S.G} (h : a ∈ D.K) : ∃ z, weightGapBound S z = a :=
  let ⟨z, _, e, _⟩ := hD.hundred_le_lam a h
  ⟨z, e.symm⟩
theorem withinBounds.log_derivative_padded_tensor (hD : D.withinBounds) (δ : D.BaseDerivation) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.germ_log_derivative δ (D.weighted_monomial χ c) = D.germ_log_derivative δ (D.l χ) + ∑ o, D.e χ o * D.germ_log_derivative δ (D.x o (c o)) := by
  simp only [germ_log_derivative, coe_padded_tensor_map]
  exact log_deriv_mul_prod_zpow δ _ _ _ (fun o => toGerm_ne_zero_iff.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (toGerm_ne_zero_iff.2 (.of_forall (hD.lNe χ)))
theorem withinBounds.exists_derivative_representatives (hD : D.withinBounds) {ρ : ℕ} (δ : Fin ρ → D.BaseDerivation) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → IsRealValued S}
    (h : ∀ f, weightGapBound S (φ f) ∈ D.K) : ∃ (d : Fin ρ → GeneratorIndex O C X Φ → IsRealValued S) (ω : Fin ρ → O → C → IsRealValued S),
      (∀ i j, weightGapBound S (d i j) = δ i (weightGapBound S (D.weightedColumnBlocks φ j))) ∧ ∀ i o b, weightGapBound S (ω i o b) = D.SampleDomain (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (extended_generator_mem_field h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (gen_mem_field (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem withinBounds.use (hD : D.withinBounds) [Nonempty C] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) {ρ : ℕ} (hTrdeg3 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.BaseDerivation) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → IsRealValued S} (hφ : ∀ f, weightGapBound S (φ f) ∈ D.K)
    {d : Fin ρ → GeneratorIndex O C X Φ → IsRealValued S} {ω : Fin ρ → O → C → IsRealValued S} (hd : ∀ i j, weightGapBound S (d i j) = δ i (weightGapBound S (D.weightedColumnBlocks φ j)))
    (hω : ∀ i o b, weightGapBound S (ω i o b) = D.SampleDomain (δ i) o b) (t : τ → IsRealValued S) (ht : ∀ x, weightGapBound S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : IsRealValued S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → QuasiUltrametricBound v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, IsAdmissibleDerivativeRow v (fun i o e => ω i o e m) (D.weightedColumnBlocks φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    weightGapBound S y / weightGapBound S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.uniformBound
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => weightGapBound S (D.weightedColumnBlocks φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact extended_generator_mem_field hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (weightGapBound S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (weightGapBound S) (hD.padded_tensor_map_base_eq χ)⟩))
  refine ratio_mem_base_of_minor_bounds h0 hGlobal3 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.weightedColumnBlocks φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.isGood D.w (fun j => hD.hundred_le_lam _ (extended_generator_mem_field hφ j))
    (by rw [eK, hTrdeg3]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (thetaPolynomialInputs 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact embedding_forall_of_components (fun z => weightGapBound S z ∈ D.k₀) (by rw [toGerm_inv, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.constantLift.2 c, inv_mem (hD.constantLift.2 c)⟩) hD.constantLift.2 hD.constantLift.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.lift14 (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht hTrdeg3
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.lNe χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have hOneLePow : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have hLeScaled : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) hOneLePow
    have hScaledNonneg : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (hLeScaled j)
    refine (det_le_of_spanned_rows (C := C) hE hR (fun j => (weight_pos3 _ _ _ _).le) hM hScaledNonneg fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, hASpec⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (hASpec _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (weight_pos3 _ _ _ _).le (zero_le_one.trans hOneLePow)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact SubFamily.one' (hScaledNonneg j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (hLeScaled j)⟩
      · exact SubFamily.one' (hScaledNonneg j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (hLeScaled j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end GaussianFiltrationData

end MixedShimura2.Special2.ResidueBox
