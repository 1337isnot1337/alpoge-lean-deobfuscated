/- Reading edition
Defines explicit polynomial bound expressions and a finite triple-product image set,
proves its cardinality and real-valued algebraic upper bounds, and uses them to establish
a scheme-level counting statement.
-/

import P.PureShimura.R.RationalActionAndHeckeSetLemmas
import P.PureShimura.M.ModularJetAlgebraStatementFramework
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT
open Transfer4 (RulePiece logT IsAdaptedPoint ForwardStep queryKey)
open W (reindexRat HasBoundedRepresentative)
open GeometricPointStabilizers (SymplecticGrowth IsSeparatedSet IsAdmissibleField)

def fiberMap {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
def hSmulFixed {R : Type} [CommSemiring R] (w P : R) : R := (1 + ((1 + w) * P + w)) * P + ((1 + w) * P + w)
open Classical in
def periodPoints2 {D₀ D : Datum2} (A : Finset (SymplecticGrowth D₀ D)) (s t : Finset (SquareMatrix D₀.n ℚ)) (u : Vec2 D₀.n ℝ) : Finset (Vec2 D.n ℝ) :=
  (A ×ˢ s ×ˢ t).image fun q => reindexRat (q.1 * q.2.1 * q.2.2) u
theorem mem_periodPoints_iff {D₀ D : Datum2} {A : Finset (SymplecticGrowth D₀ D)} {s t u b} :
    b ∈ periodPoints2 A s t u ↔ ∃ α ∈ A, ∃ g ∈ s, ∃ g' ∈ t, reindexRat (α * g * g') u = b := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨q, m, e⟩ => let ⟨a, c⟩ := Finset.mem_product.1 m
    ⟨_, a, _, (Finset.mem_product.1 c).1, _, (Finset.mem_product.1 c).2, e⟩, fun ⟨α, a, g, c, g', d, e⟩ =>
      ⟨(α, g, g'), Finset.mem_product.2 ⟨a, Finset.mem_product.2 ⟨c, d⟩⟩, e⟩⟩
theorem card_product_image_le {D₀ D : Datum2} (A : Finset (SymplecticGrowth D₀ D)) (s t u) : (periodPoints2 A s t u).card ≤ A.card * (s.card * t.card) := by
  classical
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
theorem budget_lt_floor_bound {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (MatrixInvDetDerivative : 2 ≤ U) (hJPos5 : 0 < J) (hK6 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (ten_pow_eight_le_T : 0 ≤ T)
    (hrZeroCond : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊fiberMap c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * fiberMap c U := by rw [fiberMap]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hJPos5

theorem scheme_counting_bound (S : Scheme2) : Auxiliary56.stabilizerConclusionImplication S := by
  intro hStab8 aux hLemma hHelper pl lp cls hLast D₀ cr n
  classical
  by_cases al : HasBoundedAnnihilatingPolynomial (S.C D₀)
  swap
  · exact ⟨0, fun _ X _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ projectiveNumerator => (al ⟨x, projectiveNumerator.1.1, X, size_bound_of_integral_size projectiveNumerator.1.1 projectiveNumerator.2.1⟩).elim⟩
  obtain ⟨c₁, hStab8⟩ := hStab8 D₀ cr al n
  obtain ⟨c₂, aux⟩ := aux n
  obtain ⟨c₃, lp⟩ := lp D₀ cr
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨hCoreCondition, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + hSmulFixed U (fiberMap c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (exists_pow_bound_poly_eval ((4 * .X ^ 2 + .X + hSmulFixed .X (fiberMap c₂ .X + 1)) ^ c₂)).imp fun e h U q => le_of_eq_of_le ?_ (h U q)
    simp only [hSmulFixed, fiberMap, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  generalize 2 * D₀.n ^ 2 = a at cls
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 hDegClosure projectiveNumerator projDenom projX _ cp hX st st' hFourthRoots hAlgLift
  obtain ⟨hDBound, hDown, lv, hTwoLeX, hXBound, lA, ι, Y₀, hLevelAux, hYAux, hA⟩ := id s0
  have hCoprimeLog : ∀ q, M.Coprime q → logT q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have hDyadicP := hCoprimeLog p (Nat.coprime_mul_iff_right.1 cp).1
  have hDyadicQ := hCoprimeLog p' (Nat.coprime_mul_iff_right.1 cp).2
  have hSt := pos_of_forwardStep st
  obtain ⟨hELeX, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨hCls, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 hDyadicP.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 hDyadicQ.2.2
  have fin : ∀ Q : Vec2 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (reindexRat (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ IsSeparatedSet D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ periodPoints2 A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (hAlgLift (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [mul_mem_approxClosure_data (m₁ (a α i)) (m₂ (a' α i)), mul_mem_approxClosure_data (one_mem_approxClosure hSt) (one_mem_approxClosure hSt)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, mem_periodPoints_iff.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! hundred_le_lam
  have hTBound : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (nat_add_one_le_pow hTwoLeX (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans hTwoLeX)) l')
  rw [pow_mul, pow_mul] at hundred_le_lam
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at hundred_le_lam hTBound
  push_cast at hTBound
  have hAXNonneg : 0 ≤ a * X := by positivity
  have hXLeU : X ≤ U := (pow_one X).symm.trans_le (hTBound X 1 (by linarith) (by linarith) (by omega))
  have MatrixInvDetDerivative := hTwoLeX.trans hXLeU
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, hPairData, ch, w₁, w₂, lw, pb⟩ := hStab8 D ι Y₀ hDBound hDown hLevelAux
  have hCastLeU : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (hTBound (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have hHeightW := hCastLeU w (le_self_add.trans em.pos.2.2.2.2)
  have hHeightR := hCastLeU r (le_add_self.trans em.pos.2.2.2.2)
  have hHeightWTwo := hCastLeU w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ approxClosure D₀ p E (M ^ 3), encodedChartWitness ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨hScaledNLe, hTagCapacity⟩ := mul_preserves_denominators (hA α i).1 lv.1 (hA α i).2.1 (equivariant_of_mem_approxClosure q) dg
    obtain ⟨p1, p2, hTwoPowLeAck, -, f, hResidueLift, hQuinticRel, hQuinticImage⟩ := pb _ _ hScaledNLe hTagCapacity (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, hTwoPowLeAck, by linarith, f, hResidueLift, hQuinticRel, fun i => mono37 (hQuinticImage i) (hTBound _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have hPeriodSub : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ approxClosure D₀ p E (M ^ 3) → ↑t ⊆ approxClosure D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(periodPoints2 A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := mem_periodPoints_iff.1 m
    rw [reindexRat_mul]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have hOneSub : ↑({1} : Finset (SquareMatrix D₀.n ℚ)) ⊆ approxClosure D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ one_mem_approxClosure hSt
  obtain ⟨Ξ, hXiSub, i0, hPeriodYSub, hPeriodXSub, hUnionAux⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (reindexRat · x) ⊆ Ξ ∧ periodPoints2 A {1} s₁ y ⊆ Ξ ∧ periodPoints2 A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (reindexRat · x) ∪ periodPoints2 A {1} s₁ y ∪ periodPoints2 A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x projectiveNumerator.1.1) fun m => hPeriodSub hOneSub m₁ projDenom.1.1 m) fun m => hPeriodSub m₁ m₂ projX.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_card_le_of_bounds hTwoLeX lA hELeX n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (card_product_image_le _ _ _ _))) (card_product_image_le _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, hChProp, wr⟩ := ch Ξ hXiSub
  have hLogNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at hUnionAux
  replace hChProp := gaussianRayAgreement_mono hChProp (hTBound _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := gaussianRay_section_bounds hChProp
  have hp : ∀ b ∈ A.image (reindexRat · x), HasBoundedRepresentative (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (one_mem_approxClosure hSt))).1 x projectiveNumerator.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact uniformBasisDegreeBound_mono (hs _ (hXiSub (i0 m)) _ (this (coordinateRankEmbedding_ne_zero em (hXiSub (i0 m))) (size_bound_of_integral_size projectiveNumerator.1.1 projectiveNumerator.2.1)))
      (by nlinarith [mul_le_mul hHeightWTwo hXLeU (by linarith) (by linarith)])
  obtain ⟨K, K0, F, hFProp, hZeroBounded, hLowGapTop, hShift, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h hDown ⟨⟨r, _, z, (hCastLeU _ le_rfl).trans UY, em, hPairData,
    gaussianRayAgreement_mono hChProp UY⟩, wr, lv, by linarith, by linarith, hXiSub, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (periodPoints2 A s₁ s₂ x') d Z R (hSmulFixed w (⌊fiberMap c₂ U⌋₊ + 1)) 0 hp
    (hFourthRoots.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ fiberMap c₂ U by rw [fiberMap]; positivity)
        have := ZX.trans hXLeU
        have : 0 ≤ fiberMap c₂ U := by rw [fiberMap]; positivity
        simp only [hSmulFixed]
        push_cast
        gcongr) (he U MatrixInvDetDerivative)) d.cast_nonneg) hundred_le_lam)
  have hEquivariant : ∀ α ∈ A, ∀ δ ∈ D₀.level2 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : SquareMatrix D₀.n ℚ) u, reindexRat (α * (queryKey δ.1 * g)) u = act2 γ (reindexRat (α * g) u) :=
    fun α i δ q => ((hLemma D₀ D n X Γ M A hCoreCondition s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, reindexRat_mul, reindexRat_intMatrix_eq_action]⟩
  have hGamma := (hHelper D).2.2 Γ lv.2.2.2 _ F hFProp
  have hPeriodStep : ∀ {q} (u : RulePiece q) (t₀ t₁ : Finset (SquareMatrix D₀.n ℚ)) u₀ u₁ (j : ℕ), logT q (M ^ 3) → IsAdmissibleField S M 𝒢 k X u₀ → IsAdmissibleField S M 𝒢 k X u₁ →
      ForwardStep (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ approxClosure D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.level2 3,
        ∃ δ ∈ D₀.level2 (M ^ 3), ∃ g' ∈ t₀, queryKey γ.1 * g * queryKey γ⁻¹.1 = queryKey δ.1 * g') →
      (∀ g ∈ approxClosure D₀ q E (M ^ 3), ∃ δ ∈ D₀.level2 (M ^ 3), ∃ g' ∈ t₁, g = queryKey δ.1 * g') → periodPoints2 A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, IsAdaptedPoint D F (reindexRat (α * g) u₀) ((K + j) * (⌊fiberMap c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, IsAdaptedPoint D F (reindexRat (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 hN hBeforeSub sub o α i
    by_contra! no
    obtain ⟨k', G, hIgnore, hScaledFixed, hGraphDefect, hGBound, hLocal⟩ := hShift j (periodPoints2 {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := mem_periodPoints_iff.1 m
      sub (mem_periodPoints_iff.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := mem_periodPoints_iff.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G hScaledFixed.1.1
      ((hLast _ _ _ _ _ _ _ _ _ _ z one_pos hGraphDefect).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊fiberMap c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.CramerKernelSpan.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, hInvSpec⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := hDegClosure γ c (mem_submonoid_of_congr lq.1 𝒢 (hInvSpec _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := hN g m γ c
        obtain ⟨γ₁, c2, e1⟩ := hEquivariant α i δ c1
        have hPb := (pb α i g' (m0 m')).1.2 _ (action_mem_domain2 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (action_mem_domain2 c p0.1.1)).2 _ (hLocal _ hPb _ ((hGamma γ₁ c2 _ hPb _).1 ?_))
        have := (hGamma γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change IsAdaptedPoint D F (act2 γ₁ (reindexRat (α * g') _)) _
        change IsAdaptedPoint D F (act2 γ' (reindexRat (β * g) _)) _ at this
        rwa [← e1, ← e', ← reindexRat_intMatrix_eq_action, ← reindexRat_mul, Matrix.mul_assoc, Matrix.mul_assoc, cast_inv_mul_cast2, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, reindexRat_mul, reindexRat_intMatrix_eq_action]) (by
        push_cast
        simp only [mul_one]
        exact budget_lt_floor_bound MatrixInvDetDerivative (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (hTBound _ _ E.cast_nonneg (by linarith) (by omega)))) hIgnore
          (hCastLeU w₁ (le_self_add.trans lw)) hHeightWTwo (hTBound _ _ (by positivity) (by linarith) (by omega)) hHeightR)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := hBeforeSub g c
    obtain ⟨δ', c2, g', m', e'⟩ := hN g₀ m δ⁻¹ (LinearGroup.roundedWeight_le_scaled lq.2.1 (inv_mem c1))
    obtain ⟨γ, hGammaMem, e1⟩ := hEquivariant α i _ (mul_mem c1 c2)
    have mm := mem_periodPoints_iff.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := reindexRat (α * g' * g₁) u₁)⟩
    have e2 : reindexRat (α * g₀) (reindexRat (queryKey δ.1 * g₁) u₁) = act2 γ (reindexRat (α * g' * g₁) u₁) := by
      rw [reindexRat_mul (α * g'), ← e1, castMatrix_mul3, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (queryKey δ.1),
        ← Matrix.mul_assoc (queryKey δ.1), show queryKey δ.1 * queryKey δ⁻¹.1 = 1 from evalPolynomial_mul_inv δ, Matrix.one_mul, reindexRat_mul (queryKey δ.1), ← reindexRat_mul,
        Matrix.mul_assoc]
    have := hScaledFixed.2 γ⁻¹ (inv_mem hGammaMem) _ (action_mem_domain2 (lv.2.2.2 hGammaMem) (hXiSub (sub (mem_periodPoints_iff.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [LinearGroup.arithmetic_action_inv_apply2, ← e2, show G (reindexRat (α * g₀) (reindexRat (queryKey δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact hGBound _ mm this
  obtain ⟨hFin, l, fr, q⟩ := fin (IsAdaptedPoint D F · (w * K)) (hPeriodStep v' s₁ s₂ y x' _ hDyadicQ projDenom projX st' m₁ n₁
    (fun g m γ c => e₁ _ (hCls g (m₁ m) γ c).1) e₂ hPeriodXSub fun α i => by
      obtain ⟨_, m, o⟩ := hPeriodStep v {1} s₁ x y ((K + w * K) * (⌊fiberMap c₂ U⌋₊ + 1) + w * K) hDyadicP projectiveNumerator projDenom st hOneSub (Nat.one_le_pow _ _ hSt)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← castMatrix_mul3, mul_inv_cancel, Matrix.mul_one]⟩) e₁ hPeriodYSub
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [hSmulFixed]; ring)).mp (hZeroBounded _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := hLowGapTop hFin (fun b m => ⟨1, one_mem _, b, (q b m).2, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply b).symm⟩) l fr
  exact o (q b m).1

end PureShimura2.AlgebraicIdempotentExists.Q
