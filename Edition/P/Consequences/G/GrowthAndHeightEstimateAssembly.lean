/- Reading edition
Combines growth estimates, bounds on discarded points and normalized logarithmic height
sums to assemble a conditional bound for curve data.
-/

module
public import P.Consequences.T.TriangularDerivativesAndPointSelection

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

private lemma ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma degreeLe_of_le5 {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : DegreeLe2 P g₁)
    (hg : g₁ ≤ g₂) : DegreeLe2 P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma degreeCompatible_mono3 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : DegreeCompatible F t y g₁ H f) (hg : g₁ ≤ g₂) : DegreeCompatible F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, hStepBound, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, degreeLe_of_le5 hA hg, hStepBound.trans hg, h1, h2, h3⟩

private lemma small_mono5 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : RationalPoint2 L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : Small2 D z S Ξ E) (hE : E ≤ E') : Small2 D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma iterate_forty_bounds_by_ninety_nine {G : ℕ → ℕ} (hClosure35 : GrowthClosureProperties) (hG : Good G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, hRankNeZero, -⟩ := hClosure35 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (hRankNeZero i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma lt_encard_sdiff_of_encard_le {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma normalized_log_height_sums_le {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hE2 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have hLogHeightEq : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [hLogHeightEq, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem curve_bound_of_growth_and_height : PointSelectionAndSmallnessAssembly := by
  intro hClosure35 hBaseInput12 hBaseImp hVLoc2 hBSFromBounds hTFromBounds hExpMul2 hBoundMonotone2 hLift G G' hSizeAux2 hFromBounds
  obtain ⟨hG, hGG'⟩ := hSizeAux2
  have hBS := hBSFromBounds hExpMul2 hClosure35 hLift hVLoc2 G hG hFromBounds
  have hPartitionAux2 := hTFromBounds hExpMul2 hClosure35 G hG hFromBounds
  have hBaseResult3 := hBaseImp hBaseInput12
  intro N Q err hMinConjHeight F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hDNe2 hMonicRel hHeight2 hCoverLift hq
    hCardLe41 hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, hCoordSpec11, hCoverSpec8, hCoverLiftTwo, hCoverLiftThree, hB, hFirstBound⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S hDNe2 hMonicRel hHeight2 hCoverLift hCardLe41 hΦ h𝒰 hS
  obtain ⟨hThirdBound, h2, hRegion⟩ := iterate_forty_bounds_by_ninety_nine hClosure35 hG g (N g')
  have hIterFortyLe : G^[40] g ≤ g' := hThirdBound.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {pair18 | ∃ (x : M → points2 F K) (z : RationalPoint2 P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ CompatibleSpecialization P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      IsRegularPointWithTangentBasis ρ c pair18.1 pair18.2 ∧ (∀ i, pair18.1 (.inl i) = residueValue (x i) t) ∧
      (∀ u ∈ 𝒰, pair18.1 (.inr (co u)) = z.val u ∧
        ∀ s, pair18.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (pair18.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y)))}
  have hDense3 : HasDenseRange (N g') T' := by
    intro R hRegionAux hCardGt
    have hPointMem : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      lt_encard_sdiff_of_encard_le hT hCoverLiftThree (hRegion.trans (hGG' _))
    obtain ⟨x, hPairSpec, hxAux9, hxR⟩ := hPartitionAux2 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) hDNe2
      (degreeLe_of_le5 hHeight2 (Nat.le_add_right _ _)) (by omega)
      (fun f => degreeCompatible_mono3 (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(hCoverLiftTwo h hh).1.trans (Nat.le_add_left _ _), (hCoverLiftTwo h hh).2⟩) hRegionAux hCardGt hPointMem
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (hPairSpec i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := hBoundMonotone2 F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨hxz2, p, v, hV, hPoly10, hPointAux8, hPointBound8⟩ := hFirstBound x z (fun i => (hPairSpec i).2) hz hxAux9
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(hPairSpec i).1, (hPairSpec i).2⟩, hz, hxz2, hV, hPoly10, hPointAux8, hPointBound8⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => residueValue (x i) t := funext hPoly10
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, hWitness32, hValueSpec⟩ := hMinConjHeight g' Z M ν ρ (hcard.trans hIterFortyLe)
    (fun i => (hLift (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 hIterFortyLe (hρ i)) F hQ c T'
    (fun pair18 hXiFirst => by obtain ⟨x, z, -, -, -, hV, -⟩ := hXiFirst; exact hV) hDense3
  obtain ⟨x, z, hx4, hz, hxz2, -, hPoly10, hPointAux8, hPointBound8⟩ := hWitness32
  refine ⟨x, z, fun i => ⟨(hx4 i).1, (hB _ (hx4 i).2).2.2.1, (hB _ (hx4 i).2).2.2.2⟩, hz,
    fun u hu => (hxz2 u hu).2, ?_⟩
  intro Ξ hXiSecond hImageBound
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(hxz2 u hu).1, hz.inv u (hxz2 u hu).1 (hxz2 u hu).2, (hxz2 u hu).2, (hPointAux8 u hu).1,
      fun s => ⟨hz.bounded_images_form_sublattice (.inr s) u (hxz2 u hu).1, (hPointAux8 u hu).2 s⟩⟩
  have hFrobBound : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _).trans hCoverLift
  have hX : 0 ≤ ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (ht_nonneg _) (ht_nonneg _)
  refine small_mono5
    (hBaseResult3 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU hFrobBound hXiSecond hImageBound hValueSpec) ?_
  refine normalized_log_height_sums_le c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (hCoordSpec11.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) hPointBound8

end ArithmeticResults.Curves2
