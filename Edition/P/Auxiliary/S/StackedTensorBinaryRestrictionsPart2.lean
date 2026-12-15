/- Reading edition
Introduces stacked tensors over grid boundaries and binary restrictions of tensor powers,
proving closure under word products and powering, existence of large-valued restrictions
on compact sets, and entrywise and congruence approximation bounds.
-/

module

public import P.Auxiliary.S.SequentialBoundsAndIntegralLiftsPart2
public import P.Auxiliary.S.SigmaTensorModularApproximationPart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ApproximationBounds3
variable {V : Type} {Wi2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Wi2 v)]
  [∀ v, Fintype (Wo v)]

abbrev StackedTensor (Wi2 Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : GridBoundary V m, Fin ν → Wi2 s.1.2 × Wo s.1.2) → ℚ

abbrev stackedPositions (y : V → EuclideanPlane) (m : ℕ) (s : GridBoundary V m) : EuclideanPlane := gridLabel y s.1

def isBinaryPowRestriction (T : (∀ v, Wi2 v × Wo v) → ℚ) (m R ν : ℕ) (a : StackedTensor Wi2 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((gridFamily T m R).scale2 ν).weightedContraction u θ

variable {T : (∀ v, Wi2 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def flattenFinEquiv (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem wordProduct_isBinaryPowRestriction {a : ι → StackedTensor Wi2 Wo m ν} (h : ∀ i, isBinaryPowRestriction T m R ν (a i))
    (w : Fin n → ι) :
    isBinaryPowRestriction T m R (n * ν) fun x => wordTensor a w fun s => flattenFinEquiv _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hThetaNew, he⟩ := StructuralData.eval_tensorPow_eq_prod (gridFamily T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', hThetaNew, funext fun x ↦ ?_⟩
  rw [he]
  simp only [wordTensor, ha]
  rfl

theorem isBinaryPowRestriction.exists_nonzero_mul_degree {a : StackedTensor Wi2 Wo m ν} (h : isBinaryPowRestriction T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : StackedTensor Wi2 Wo m (n * ν), isBinaryPowRestriction T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : GridBoundary V m → EuclideanPlane), G.val (mkLabeled a' p) = n * G.val (mkLabeled a p) := by
  let a' : StackedTensor Wi2 Wo m (n * ν) := fun x ↦
    wordTensor (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ flattenFinEquiv _ n ν (x s)
  have e : Equivalent a' (scale2 n a) := Equivalent.of_equiv3 (fun s ↦ flattenFinEquiv _ n ν) fun _ ↦ rfl
  exact ⟨a', wordProduct_isBinaryPowRestriction (fun _ ↦ h) _, e.2.upper_companion.ne_zero_of_ne_zero (tensorPow_ne_zero h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem exists_finite_cover [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (hLowerBound18 : ∀ G ∈ K, HasSpreadGain G T y c) (hs : ∀ G ∈ K, s < G.val (mkLabeled T y))
    (m : ℕ) :
    ∃ (r basePoint5 : ℕ), 0 < basePoint5 ∧ ∀ ν, basePoint5 ∣ ν → ∃ a : Fin r → StackedTensor Wi2 Wo m ν,
      (∀ i, isBinaryPowRestriction T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (mkLabeled (a i) (stackedPositions y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (isBinaryPowRestriction T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (mkLabeled b (stackedPositions y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, hApproximation, hFormula⟩ := exists_binary_grid_eval_lower_bound G h0 y (hLowerBound18 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, hApproximation⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu hNuPos4 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (mkLabeled (b G.1) (stackedPositions y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.continuous_val2 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (isBinaryPowRestriction T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (mkLabeled c (stackedPositions y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', hANewSpec⟩ := (hb G hG).1.exists_nonzero_mul_degree (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [hANewSpec]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ hNuPos4 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, hGMem⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G hGMem⟩

theorem abs_wordProduct_le_exp {a : ι → StackedTensor Wi2 Wo m ν} (ha : ∀ i, isBinaryPowRestriction T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : HasSequentialBound T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(wordTensor a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [wordTensor, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact grid_pow_transform_abs_le hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem exists_controlledApprox_wordProduct (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, Wi2 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mkLabeled Y y) ≤ F.val (mkLabeled T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.halfSupportIntegral (stackedPositions y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → StackedTensor Wi2 Wo m ν), (∀ i, isBinaryPowRestriction T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, ControlledApprox F (stackedPositions y m) (wordTensor a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (mkLabeled T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exists_grid_pow_integral_approx F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := wordProduct_isBinaryPowRestriction ha w
  obtain ⟨b, hBSpec16, hBAux, hBEstimate, hBSpec⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (flattenFinEquiv _ n ν).symm (z s), fun z ↦ hBSpec16 _,
    fun z ↦ (hBAux _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hBEstimate fun s ↦ (flattenFinEquiv _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : RatRestricts _ b := RatRestricts.sub' (fun s ↦ (flattenFinEquiv _ n ν).symm) fun _ ↦ rfl
  have := hBSpec (hres.ne_zero_of_ne_zero hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.upper_companion hres _).trans ?_
  push_cast at *
  nlinarith

end AuxiliaryTheory.PlanarValuation.ApproximationBounds3
