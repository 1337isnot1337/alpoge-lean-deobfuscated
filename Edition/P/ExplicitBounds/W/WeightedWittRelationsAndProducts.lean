/- Reading edition
Establishes weight bounds for products and renamed Witt coordinates and shows that
polynomial identities on the denominator chart persist under products and powers.
-/

import P.ExplicitBounds.W.WittConstantFrobeniusPower
import P.ExplicitBounds.W.WittVectorAndLatticeBoundInputs
import P.ExplicitBounds.W.WittPolynomialWeightFiltration

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithBounds.Construction6 (TruncWittPoly vanishesOnGraph renameWittVariables denominatorPower coordinatePower wittEval
    clearedFractionVector relationSubmodule)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_weight_at_most_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : TruncWittPoly K n ι}
    (h : A ∈ weightAtMost p _ K ω x) (hxy : x ≤ y) : A ∈ weightAtMost p _ K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

theorem prod_mem_weightAtMost2 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → TruncWittPoly K n ι)
    (h : ∀ j, A j ∈ weightAtMost p _ K ω γ) : ∏ j, A j ∈ weightAtMost p _ K ω (a * γ) := by
  simpa using ArithBounds.WittPolynomials.prod_mem_weightAtMost Finset.univ A (fun _ => γ) fun j _ => h j

theorem mul_mem_mul_weight_at_most_add {ι : Type} {M : Submodule K (TruncWittPoly K n ι)} {c c' : ℝ}
    {x y : TruncWittPoly K n ι} (hx : x ∈ M * weightAtMost p _ K 1 c) (hy : y ∈ weightAtMost p _ K 1 c') :
    x * y ∈ M * weightAtMost p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (mul_mem_weightAtMost hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem relationSpace_mul_weight_mono {ι κ : Type} (r : CoordinateFamily p κ (TruncWittPoly K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    ArithmeticCore.relationSpace p K n b r * weightAtMost p _ K 1 c ≤ ArithmeticCore.relationSpace p K n k r * weightAtMost p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    mem_weight_at_most_of_le h (by exact_mod_cast hb))) fun _ h => mem_weight_at_most_of_le h hc

private def uniformCoordIndex {ι : Type} (l : ι) (j : ℕ) (h : j < n) : CoordIndex fun _ : ι => n := ⟨(l, j), h⟩

theorem frobenius_coord_mem_weight_one {ι : Type} (hn : 0 < n) (l : ι) :
    frobeniusVariable p K n l ∈ weightAtMost p _ K 1 1 := by
  have hu : (wittVariables p (fun _ : ι => n) K l).coeff 0 = (X (uniformCoordIndex l 0 hn) : TruncWittPoly K n ι) :=
    dite_eq_left hn
  rw [frobeniusVariable, hu, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, uniformCoordIndex, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem rename_inl_wittVariables_coeff {α β : Type} (a : α) (j : ℕ) :
    renameWittVariables p K n (Sum.inl : α → α ⊕ β) ((wittVariables p (fun _ : α => n) K a).coeff j) =
      (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = X (uniformCoordIndex a j h) := dite_eq_left h
    rw [e, renameWittVariables, ev, aeval_X]
    rfl
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem chart_vanishing_prod_sub_pow_mul {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → TruncWittPoly K n (α ⊕ β))
    (g : TruncWittPoly K n (α ⊕ β)) (h : ∀ j, vanishesOnGraph p K n den num (P j - g * R j)) :
    vanishesOnGraph p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem chart_vanishing_pow_sub_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : TruncWittPoly K n (α ⊕ β)} (a : ℕ)
    (h : vanishesOnGraph p K n den num (Y - Z)) :
    vanishesOnGraph p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_frobenius_coord_eq_rename {α β : Type} (u : α) :
    coordinatePower p K n (β := β) u = renameWittVariables p K n Sum.inl (frobeniusVariable p K n u) := by
  rw [frobeniusVariable, map_pow, rename_inl_wittVariables_coeff]
  rfl

theorem denominator_lift_eq_rename {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denominatorPower p K n (β := β) den =
      renameWittVariables p K n Sum.inl ((wittEval p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, denominatorPower]
  congr 1
  have hWittMapComp : (WittVector.map (renameWittVariables p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittEval p K (wittVariables p (fun _ : α => n) K)) =
        wittEval p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittEval, comp_eval₂Hom, wittEval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (rename_inl_wittVariables_coeff a j)
  rw [← hWittMapComp, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denominator_lift_mem_weightAtMost {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    denominatorPower p K n (β := β) den ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := by
  have key : denominatorPower p K n (β := β) den = ((frobeniusConstantCoeff3 p n (TruncWittPoly K n (α ⊕ β))).comp
      (wittEval p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittEval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobeniusConstantCoeff3 p n (TruncWittPoly K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (TruncWittPoly K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (TruncWittPoly K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobenius_constant_coeff_apply2, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le
    (ArithBounds.WittPolynomials.prod_mem_weightAtMost _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => pow_mem_weight_le (frobenius_coord_mem_weight_one (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem exists_uniform_witt_relation_bounds (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → denominatorPower p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → CoordinateDualityTransfer p K n den num e u τ γ κ k →
      BoundedFrobeniusLiftReduction p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hFrob hτ hFrameCond
  classical
  obtain ⟨m, P, R, A, h, hPR, hFrameAux, hhom, hY⟩ := hFrameCond
  obtain ⟨hRegular, -, -, hIterRegular, -⟩ := witt_coordinate_results p K n
  obtain ⟨T, hTAdd, hFirst, hHomogeneous, hTSpec⟩ := hRegular α β den num N 1 hn one_pos hden hnum hFrob
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := denominatorPower p K n (β := β) den
  set H : TruncWittPoly K n (α ⊕ β) := wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h)
  set leftCoord : TruncWittPoly K n (α ⊕ β) := coordinatePower p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hUnitBounds : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := denominator_lift_mem_weightAtMost hn hden
  have hH : H ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_lift_exactWeight (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_weightAtMost_iff.2 fun c hc => le_of_eq (mem_exactWeight_iff.1 h1 c hc)
  have hLeftCoordWeight : leftCoord ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 1 := frobenius_coord_mem_weight_one hn (Sum.inl u : α ⊕ β)
  have hWeightTransfer : ∀ (c : ℝ) (x : TruncWittPoly K n α), x ∈ weightAtMost p _ K 1 c →
      renameWittVariables p K n Sum.inl x ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (hIterRegular Sum.inl Sum.inl_injective).1 1 c x hx
  have hTWeightBound : ∀ x : TruncWittPoly K n (α ⊕ β), x ∈ weightAtMost p _ K 1 (a * k) → T x ∈ weightAtMost p _ K 1 k' := by
    refine fun x hx => mem_weight_at_most_of_le (hHomogeneous 1 1 _ x zero_le_one hUnitBounds hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have hWeightEq : ∀ c : ℕ, relationSubmodule p K n ((1 : ℕ) : ℝ) c (clearedFractionVector p K n den num) =
      ArithmeticCore.relationSpace p K n c (clearedFractionVector p K n den num) :=
    fun c => by simp only [relationSubmodule, ArithmeticCore.relationSpace, Nat.cast_one]
  let 𝒳 : Submodule K (TruncWittPoly K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, hFrameAux, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTWeightBound _ (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hHomogeneous τ t₀ _ _ ht₀ hτ (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - leftCoord ^ a * B) ∈
          ArithmeticCore.relationSpace p K n k' (clearedFractionVector p K n den num) * weightAtMost p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTWeightBound _ (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hPolyCondition2 := chart_vanishing_prod_sub_pow_mul (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) leftCoord fun j => (hPR (f j)).2.2.2.2
      have hIndexWeightEq : ∏ j, P (f j) - leftCoord ^ a * ∏ j, R (f j) ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_weight_at_most_of_le (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.1) ?_)
          (mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le hLeftCoordWeight a)
            (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := hTSpec b _ hb1 hIndexWeightEq hPolyCondition2
      have hTDiff : T (∏ j, P (f j) - leftCoord ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - leftCoord ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, left_frobenius_coord_eq_rename, ← map_pow, hTAdd]
      rw [hWeightEq, hTDiff] at hT
      have hmul := mul_mem_mul_weight_at_most_add hT (pow_mem_weight_le hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine relationSpace_mul_weight_mono _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : TruncWittPoly K n (α ⊕ β) := ∑ i, renameWittVariables p K n Sum.inl (A i) * P i with hYDef
    have hYPowExpand : Y ^ a =
        ∑ f : Fin a → Fin m, renameWittVariables p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hYDef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => renameWittVariables p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have hPolyCondition2 : vanishesOnGraph p K n den num ((D * H) ^ a - Y ^ a) := chart_vanishing_pow_sub_pow a hY
    have hYWeight : Y ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weightAtMost (hWeightTransfer _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hIndexWeightEq : (D * H) ^ a - Y ^ a ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_weight_at_most_of_le (pow_mem_weight_le (mul_mem_weightAtMost hD hH) a) ?_)
        (mem_weight_at_most_of_le (pow_mem_weight_le hYWeight a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTSpec b _ hb1 hIndexWeightEq hPolyCondition2
    rw [hWeightEq] at hT
    have hDHPowEq : (D * H) ^ a = renameWittVariables p K n Sum.inl
        (((wittEval p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          wittFrobeniusSubstitution p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hIterRegular Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← denominator_lift_eq_rename]
      rfl
    have hTProdPow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hDHPowEq, hTAdd, hFirst, ← hDHPowEq]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, renameWittVariables p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYPowExpand, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTAdd _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (renameWittVariables p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, hTProdPow, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        ArithmeticCore.relationSpace p K n k' (clearedFractionVector p K n den num) * weightAtMost p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine relationSpace_mul_weight_mono _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le hD _)
        (hWeightTransfer _ _ (prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
