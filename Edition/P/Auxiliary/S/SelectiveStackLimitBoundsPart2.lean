/- Reading edition
Proves rank subadditivity estimates for sum rows, exponential scaling of eigen-tagged
ranks, radius and limit behaviour of selective stacks, and a lower bound on stacked system
limits from a polynomial inequality.
-/

module

public import P.Auxiliary.S.ScaleShiftPairValueIdentitiesPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem rank_le_inl_add_inr (b : R) (a : μ ⊕ ι → C) :
    r.onesRank (fun _ : Unit => b) a ≤
      r.onesRank (fun _ : Unit => b) (a ∘ .inl) + r.onesRank (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold OrderedMatrixRank.onesRank
  exact_mod_cast hr

theorem rank_add_sum_le_comp_injective (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.onesRank (fun _ : Unit => b) a + ∑ m, r.one2 b (a (e m)) ≤
      r.onesRank (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one2 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.onesRank (fun _ : Unit => b) a = r.onesRank (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.reindex3 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := rank_le_inl_add_inr r b (a ∘ E)
  have h2 := r.rank_le_sum_one (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.one2 b (a i) = ∑ m, r.one2 b (a (e m)) + ∑ j, r.one2 b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold OrderedMatrixRank.onesRank at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem eigen_tag_shift_eq_exp_mul {C R : Type} {r : TaggedMatrixRank C R} (hr : r.IsEigen) (b : Tag R) (c : C) (h : ℝ) :
    r.one2 b ⟨c, h⟩ = Real.exp h * r.one2 b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [OrderedMatrixRank.one2, Function.comp_def, Tag.up] using this

def stackedSystem {A : Type} [Fintype A] (l : ℝ) (c : Compatibility A) (n : ℕ) : WeightedTensor :=
  matrixPair l (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A)
    (fun i : Fin (n + 1) => Compatibility.stack fun p => if p = i then Compatibility.basis2 A else c) fun _ _ => 1

def boolShiftSystem {A : Type} [Fintype A] (l : ℝ) (c : Compatibility A) (β : ℝ) : WeightedTensor :=
  matrixPair l (fun _ : Unit => Compatibility.basis2 A) (fun o : Bool => if o then c.up β else Compatibility.basis2 A)
    fun _ _ => 1

def selectiveStack {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) : Compatibility (P → A) :=
  Compatibility.stack fun p => if f p then c else Compatibility.basis2 A

theorem selective_stack_up_eq {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) (l β : ℝ) :
    (selectiveStack c f).up (l * ∑ p, if f p then β else 0) =
      Compatibility.stack fun p => if f p then c.up (l * β) else Compatibility.basis2 A := by
  rw [mul_sum, selectiveStack, ← stack_up_eq_up_sum]
  congr 1; funext p
  cases f p <;> simp [Compatibility.up, Compatibility.basis2]

theorem selective_stack_radius_le {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) :
    (selectiveStack c f).radius2 ≤ Fintype.card P * c.radius2 := by
  refine (Compatibility.radius_stack_le_sum _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [Compatibility.radius2, Compatibility.basis2] using c.radius_nonneg
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, Compatibility (𝒜 σ)}

theorem tendsto_selective_stack_ex {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (pair2 l (Compatibility.basis2 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (pair2 l (Compatibility.stack fun _ : ι => Compatibility.basis2 (𝒜 σ)) (selectiveStack (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [selectiveStack, pair_ex_stack]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    have := h
    simp [ex_identity_pair_eq_one F hl.le]
  · simpa using hP

theorem exists_stack_limit_inequality (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).radius2) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (pair2 l (Compatibility.basis2 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (boolShiftSystem l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (stackedSystem l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : VanishingRadius (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => selectiveStack (c σ) f := fun f =>
    squeeze_zero (fun _ => Compatibility.radius_nonneg _) (fun σ => selective_stack_radius_le (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : VanishingRadius (𝒰 : Filter S)
      fun (_ : Unit) σ => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => Compatibility.radius_nonneg _)
      (fun _ => (Compatibility.radius_stack_le_sum _).trans (by simp [Compatibility.radius2, Compatibility.basis2])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := exists_eigen_rank_ultralimit F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (tendsto_selective_stack_ex F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have hOneEqProd (f) : r.one2 ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    have h := ConvergesToForm.one2 (𝒜 := fun σ => Fin (n + 1) → 𝒜 σ) (r := r)
      (u := fun (f : Fin (n + 1) → Bool) σ => selectiveStack (c σ) f)
      (t := fun (_ : Unit) σ => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 (𝒜 σ)) F hr f ()
    rw [ha, eigen_tag_shift_eq_exp_mul hs, tendsto_nhds_unique h (tendsto_selective_stack_ex F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.one2 ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [hOneEqProd, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have hSumOneEqPow : ∑ f, r.one2 ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [hOneEqProd]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.onesRank (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, up_zero, selective_stack_up_eq] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := matrix_pair_ex_pow_le_stack F (P := Fin (n + 1)) l hl (Compatibility.basis2 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else Compatibility.basis2 (𝒜 σ)
    rw [Fintype.card_fin] at this
    exact this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, up_zero] at hN
  refine ⟨r.onesRank (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp only [stackedSystem, selectiveStack, he, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  have hshift : r.onesRank (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.onesRank (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have hOneFamilyBound := rank_add_sum_le_comp_injective r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, hSumOneEqPow] at hOneFamilyBound
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hOneFamilyBound
  push_cast at hOneFamilyBound
  linarith

theorem stack_limit_lower_bound_of_ineq {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with hQAux
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have hTangentLeTPow : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have hOneAddInvPowLeExp : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have hQAddOnePowUpper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [hQAux, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end AuxiliaryTheory.PlanarValuation.BoostedLimit
