/- Reading edition
Proves that chart representatives of differences, negatives, sums, multiples and finite
sums of points with bounded coordinates again have bounded coordinates, with iterated
growth function bounds, and extracts bounded transcendence bases.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ]

private theorem one_le_of_exceptional {σ : Type} {t : σ → L} {g : ℕ} (h : Exceptional2 g t) : 1 ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := h
  by_contra hg
  have h0 : H.totalDegree = 0 := by have := hb.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [h0, hz, map_zero])

theorem algOfSize_theta {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (y : τ → L) :
    AlgOfSize2 g y (algebraMap S.k L θ) := by
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨μ, hμ, hb, hz⟩ := hD.2.1
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap S.k L θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap S.k L ∘ fun _ => θ := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem alg_of_size_aeval_div_aeval {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) {g : ℕ} {y : τ → L} (hy : AlgebraicIndependent ℚ y)
    {n : Type} (w : n → L) (hw : ∀ i, AlgOfSize2 g y (w i)) {a b : MvPolynomial n ℤ} (ha : Bounded2 g a)
    (hb : Bounded2 g b) (h0 : aeval w b ≠ 0) : AlgOfSize2 (G g) y (aeval w a / aeval w b) :=
  (hG { K := L, τ := τ, y := y, indep := hy } g n).1 w _ hw ⟨a, b, ha, hb, h0, mul_div_cancel₀ _ h0⟩

private theorem exists_chart_of_poly_coords {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {n : Type} (w : n → L) (hw : ∀ i, AlgOfSize2 g y (w i))
    (a : Fin (S.r + 1) → MvPolynomial n ℤ) (ha : ∀ l, Bounded2 g (a l)) {P : S.G.RationalPoint2 L}
    (hP : P.Has2 fun l => aeval w (a l)) : ∃ o z, S.ω.InChart2 o z ∧ P.Has2 z ∧ ∀ l, AlgOfSize2 (G g) y (z l) := by
  obtain ⟨o, ho, h0⟩ := hP.has_open_chart
  have hP' := hP.smul (inv_ne_zero h0)
  refine ⟨o, (aeval w (a o))⁻¹ • fun l => aeval w (a l), ⟨ho, ?_, fun i => hP'.satisfies_equations S.homogeneous i⟩,
    hP', fun l => ?_⟩
  · simp [h0]
  · have := alg_of_size_aeval_div_aeval hG hy w hw (ha l) (ha o) h0
    simpa [div_eq_inv_mul] using this

theorem exists_chart_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {P : S.G.RationalPoint2 L} {x : Fin (S.r + 1) → L} (hx : P.Has2 x)
    (hs : ∀ l, AlgOfSize2 g y (x l)) :
    ∃ o z, S.ω.InChart2 o z ∧ P.Has2 z ∧ ∀ l, AlgOfSize2 (G g) y (z l) := by
  have h1 : 1 ≤ g := one_le_of_exceptional (hs 0)
  exact exists_chart_of_poly_coords S hG hy x hs (fun l => X l) (fun l => (bounded_X l).mono h1) (by simpa using hx)

private theorem aeval_theta_subst (θ : S.k) (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → L)
    (q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ) :
    aeval x (aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q :
        MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) =
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem exists_chart_sub_bounded_mono {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) {g m : ℕ} (hgm : g ≤ m) {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.RationalPoint2 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.Has2 x) (hx' : Q.Has2 x') (hs : ∀ l, AlgOfSize2 m y (x l))
    (hs' : ∀ l, AlgOfSize2 m y (x' l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (P - Q).Has2 z ∧ ∀ l, AlgOfSize2 (G m) y (z l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete L P Q x x' hx hx'
  obtain ⟨_, -, hGrowthAux3⟩ := id hS
  choose q hq hqBound2 using hGrowthAux3 j
  have hsub : (P - Q).Has2 fun l => aeval (Sum.elim x x') (S.G.law j l) := S.G.sound L P Q x x' hx hx' j l₀ hj
  have hSubset4 : (P - Q).Has2 fun l =>
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) (Sum.elim x x')) (q l) := by
    convert hsub using 2 with l
    rw [← hqBound2 l, aeval_theta_subst]
  refine exists_chart_of_poly_coords S hG hy _ (fun o => ?_) q (fun l => (hq l).mono hgm) hSubset4
  rcases o with _ | i | i
  · exact (algOfSize_theta S hS y).mono hgm
  · exact hs i
  · exact hs' i

theorem exists_chart_sub_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ)
    {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.RationalPoint2 L} {x x' : Fin (S.r + 1) → L} (hx : P.Has2 x)
    (hx' : Q.Has2 x') (hs : ∀ l, AlgOfSize2 g y (x l)) (hs' : ∀ l, AlgOfSize2 g y (x' l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (P - Q).Has2 z ∧ ∀ l, AlgOfSize2 (G g) y (z l) :=
  exists_chart_sub_bounded_mono S hG le_rfl hS hy hx hx' hs hs'

private theorem exists_chart_neg_bounded_mono {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.RationalPoint2 L}
    {x : Fin (S.r + 1) → L} (hx : P.Has2 x) (hs : ∀ l, AlgOfSize2 m y (x l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (-P).Has2 z ∧ ∀ l, AlgOfSize2 (G^[2] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := exists_chart_sub_bounded_mono S hG hgm hS hy hx hx hs hs
  have hm : m ≤ G m := (hG'.lowerTail m).le
  obtain ⟨o, w, hw, hGeneratedAux, hws⟩ := exists_chart_sub_bounded_mono S hG (hgm.trans hm) hS hy hz hx hzs fun l => (hs l).mono hm
  exact ⟨o, w, hw, by simpa using hGeneratedAux, hws⟩

private theorem exists_chart_add_bounded_mono {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.RationalPoint2 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.Has2 x) (hx' : Q.Has2 x') (hs : ∀ l, AlgOfSize2 m y (x l))
    (hs' : ∀ l, AlgOfSize2 m y (x' l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (P + Q).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := exists_chart_neg_bounded_mono S hG hG' hgm hS hy hx' hs'
  have hm : m ≤ G^[2] m := hG'.le_growth_iterate 2 m
  obtain ⟨o, w, hw, hGeneratedAux, hws⟩ := exists_chart_sub_bounded_mono S hG (hgm.trans hm) hS hy hx hz (fun l => (hs l).mono hm) hzs
  exact ⟨o, w, hw, by simpa [sub_eq_add_neg] using hGeneratedAux, hws⟩

theorem exists_chart_neg_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.RationalPoint2 L} {x : Fin (S.r + 1) → L}
    (hx : P.Has2 x) (hs : ∀ l, AlgOfSize2 g y (x l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (-P).Has2 z ∧ ∀ l, AlgOfSize2 (G^[2] g) y (z l) :=
  exists_chart_neg_bounded_mono S hG hG' le_rfl hS hy hx hs

theorem exists_chart_add_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.RationalPoint2 L}
    {x x' : Fin (S.r + 1) → L} (hx : P.Has2 x) (hx' : Q.Has2 x') (hs : ∀ l, AlgOfSize2 g y (x l))
    (hs' : ∀ l, AlgOfSize2 g y (x' l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (P + Q).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3] g) y (z l) :=
  exists_chart_add_bounded_mono S hG hG' le_rfl hS hy hx hx' hs hs'

private theorem exists_chart_sum_bounded_succ {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) (n : ℕ)
    (P : Fin (n + 1) → S.G.RationalPoint2 L) (x : Fin (n + 1) → Fin (S.r + 1) → L) (hx : ∀ i, (P i).Has2 (x i))
    (hs : ∀ i l, AlgOfSize2 g y (x i l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (∑ i, P i).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3 * (n + 1)] g) y (z l) := by
  induction n with
  | zero =>
    obtain ⟨o, z, hz, hPz, hzs⟩ := exists_chart_bounded S hG hy (hx 0) (hs 0)
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  | succ n ih =>
    obtain ⟨-, z, -, hz, hzs⟩ := ih (fun i => P i.castSucc) (fun i => x i.castSucc) (fun i => hx _) fun i => hs _
    have hm : g ≤ G^[3 * (n + 1)] g := hG'.le_growth_iterate _ g
    obtain ⟨o, w, hw, hGeneratedAux, hws⟩ := exists_chart_add_bounded_mono S hG hG' hm hS hy hz (hx (Fin.last _)) hzs
      fun l => (hs _ l).mono hm
    refine ⟨o, w, hw, by rw [Fin.sum_univ_castSucc]; exact hGeneratedAux, fun l => ?_⟩
    have e : 3 * (n + 1 + 1) = 3 + 3 * (n + 1) := by ring
    rw [e, Function.iterate_add_apply]
    exact hws l

theorem exists_chart_sum_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {n : ℕ} (hn : 0 < n)
    (P : Fin n → S.G.RationalPoint2 L) (x : Fin n → Fin (S.r + 1) → L) (hx : ∀ i, (P i).Has2 (x i))
    (hs : ∀ i l, AlgOfSize2 g y (x i l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (∑ i, P i).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3 * n] g) y (z l) := by
  cases n with
  | zero => omega
  | succ n => exact exists_chart_sum_bounded_succ S hG hG' hS hy n P x hx hs

theorem exists_chart_nsmul_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (hG' : Good G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hm : 0 < m) {P : S.G.RationalPoint2 L}
    {x : Fin (S.r + 1) → L} (hx : P.Has2 x) (hs : ∀ l, AlgOfSize2 g y (x l)) :
    ∃ o z, S.ω.InChart2 o z ∧ (m • P).Has2 z ∧ ∀ l, AlgOfSize2 (G^[3 * m] g) y (z l) := by
  obtain ⟨o, z, h1, h2, h3⟩ := exists_chart_sum_bounded S hG hG' hS hy hm (fun _ => P) (fun _ => x) (fun _ => hx)
    fun _ => hs
  exact ⟨o, z, h1, by simpa using h2, h3⟩

theorem exists_bounded_transcendence_basis {G : ℕ → ℕ} (hG : Size2.HasTranscendenceBound G) (hG' : Good G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (hτ : Fintype.card τ ≤ g) (x : Fin (S.r + 1) → L) (hr : S.r + 1 ≤ g)
    (hs : ∀ l, AlgOfSize2 g y (x l)) :
    ∃ T : Finset (Fin (S.r + 1)), AlgebraicIndependent ℚ (fun t : T => x t) ∧
      ∀ l, AlgOfSize2 (G g) (fun t : T => x t) (x l) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset (Fin (S.r + 1)) => AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))) := (Finset.mem_filter.1 hT).2
  refine ⟨T, hTi, fun l => ?_⟩
  by_cases hl : l ∈ T
  · refine ⟨X none - X (some ⟨l, hl⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
    exact ((bounded_X _).sub2 (bounded_X _)).mono (hG'.add_two_le_growth g |>.trans' (by omega))
  · refine hG { K := L, τ := τ, y := y, indep := hy } g (Option T) _ ⟨hτ, ?_, fun o => ?_⟩ fun hind => ?_
    · have : T.card ≤ S.r := by
        have := Finset.card_le_card (Finset.subset_univ T)
        have h2 : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hl (h ▸ Finset.mem_univ l)⟩
        have := Finset.card_lt_card h2
        simp at this
        omega
      simp
      omega
    · rcases o with _ | t
      · exact hs l
      · exact hs t
    · have hStepError := (AlgebraicIndependent.option_iff.1 hind).2
      have hInsert : AlgebraicIndepOn ℚ x (insert l (T : Set (Fin (S.r + 1)))) :=
        hTi.insert (by rwa [Set.image_eq_range])
      have := hmax (insert l T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hInsert⟩)
      rw [Finset.card_insert_of_notMem hl] at this
      omega

theorem algebraic_independent_iff_rat [Algebra S.E L] {n : Type} (x : n → L) :
    AlgebraicIndependent S.E x ↔ AlgebraicIndependent ℚ x := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact ⟨fun h => h.restrictScalars (algebraMap ℚ S.E).injective, fun h => h.extendScalars S.E⟩

end ArithmeticResults.LogCotangent2.ProductCompatibility
