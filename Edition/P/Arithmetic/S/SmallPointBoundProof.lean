/- Reading edition
Combines valuative centers on atlas charts with transcendence degree bounds to establish
the small point bound for lifted growth functions.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open NumberField ArithmeticCore.V ArithmeticCore.V.Vojta Variety2

namespace SmallPointBoundAssembly

theorem exceptional_mono {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem self_le_of_isGrowthFunction4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem val_inv16 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [RationalPoint2.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem bound_factorial_le_of_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
    {a b : ℕ} (h : a ≤ b) : w.bound (factorialPNat a) ≤ w.bound (factorialPNat b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : factorialPNat b = factorialPNat a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (factorialPNat a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem exists_chart_coords_in_valuation_ring (hC : ValuativeCenterExists) {k : Type} [Field k] [NumberField k] {V : Variety2 k}
    {q s : ℕ} (𝒜 : V.Atlas2 q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    ContainsCoords.mem_of_mem_adjoin (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.embedCoordVars i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev toIndependentParameterField4 {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s) :
    IndependentParameterField where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem atlas_dim_le {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end SmallPointBoundAssembly

open SmallPointBoundAssembly in
theorem small_point_bound_holds : SmallPointBoundAssembly := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P hU4
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (self_le_of_isGrowthFunction4 hG)
  have h₁ : g ≤ G g := self_le_of_isGrowthFunction4 hG g
  have h₂ : G g ≤ G (G g) := self_le_of_isGrowthFunction4 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, hEvalAux, hz⟩ := hP k V q s 𝒜 F P (hU4 0)
  have hSize19 : 𝒜.Size2 (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => exceptional_mono (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ hSize19 with hex | hgen
  · exact Or.inl (exceptional_mono h₄ hex)
  refine Or.inr fun w i hLocal3 j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.value2 (𝒜.t i j))
  have hinv : ∀ i, AlgOfSize2 (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (toIndependentParameterField4 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (atlas_dim_le 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (toIndependentParameterField4 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := exists_chart_coords_in_valuation_ring hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (factorialPNat (G (G g))) := ((hL F).2.1 w _ 1).1
  have hVal2 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    val_inv16 z (hgen _ (exceptional_mono (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (exceptional_mono h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.value2 (𝒜.t i₀ (φ i₀))) ≤ w.bound (factorialPNat (G (G g))) := by
    obtain ⟨-, hNormInv, hTermNonneg3, -⟩ := (hL F).1 w (P.value2 (𝒜.t i₀ (φ i₀))) 0
    rw [hVal2, hEvalAux, hNormInv] at hi₀
    rcases hTermNonneg3.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (hLocal3.2 i₀ (hU4 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (bound_factorial_le_of_le hL w h₃)

end ArithmeticCore.Complete2
