/- Reading edition
Proves closure properties of monomial spans under products and powers, and uses a
quadratic relation to show adjoining a variable at most doubles the dimension.
-/

import Mathlib
import P.AdditionalResults.M.MonomialSpansAndCountingStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.SpanDimension

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem mono_mem_monomial_span {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : CellAssignment => mono τ x β a (u : ℂ)) ∈ monomialSpan4 τ CellAssignment x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem mem_span_congr {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : CellAssignment → ℂ}
    (h : f ∈ monomialSpan4 τ CellAssignment x D E S') (hD : D = D') (hE : E = E') : f ∈ monomialSpan4 τ CellAssignment x D' E' S' :=
  hD ▸ hE ▸ h

theorem mono_mul (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, monomialEval4, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem mul_mem_span2 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : CellAssignment → ℂ}
    (hf : f ∈ monomialSpan4 τ CellAssignment x D E S') (hg : g ∈ monomialSpan4 τ CellAssignment x D' E' S') :
    f * g ∈ monomialSpan4 τ CellAssignment x (D + D') (E + E') S' := by
  have key : monomialSpan4 τ CellAssignment x D E S' * monomialSpan4 τ CellAssignment x D' E' S' ≤ monomialSpan4 τ CellAssignment x (D + D') (E + E') S' := by
    unfold monomialSpan4
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, hAEq9, rfl⟩, g, ⟨β', hβ', a', ha', hEq, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (hAEq9 k) (hEq k)
    · funext u
      exact mono_mul τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem one_mem_monomial_span {S' : Finset (Fin n)} : (1 : CellAssignment → ℂ) ∈ monomialSpan4 τ CellAssignment x 0 0 S' := by
  have h := mono_mem_monomial_span τ CellAssignment x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, monomialEval4]

theorem pow_mem_monomial_span {S' : Finset (Fin n)} {p : CellAssignment → ℂ} (hp : p ∈ monomialSpan4 τ CellAssignment x 1 1 S') (m : ℕ) :
    p ^ m ∈ monomialSpan4 τ CellAssignment x m m S' := by
  induction m with
  | zero => simpa using one_mem_monomial_span τ CellAssignment x
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_span2 τ CellAssignment x ih hp

theorem coordinate_mem_monomial_span {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : CellAssignment => ((x u j : ℤ) : ℂ)) ∈ monomialSpan4 τ CellAssignment x 1 E S' := by
  have h := mono_mem_monomial_span τ CellAssignment x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, monomialEval4, Pi.single_apply]

theorem coordinate_mul_tau_mem_monomial_span {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : CellAssignment => ((x u j : ℤ) : ℂ) * τ u k) ∈ monomialSpan4 τ CellAssignment x 1 1 S' := by
  have h := mono_mem_monomial_span τ CellAssignment x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, monomialEval4, Pi.single_apply]

theorem coord_mul_tau_mem {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ CellAssignment, τ u k = w) :
    (fun u : CellAssignment => ((x u j : ℤ) : ℂ) * τ u k) ∈ monomialSpan4 τ CellAssignment x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact coordinate_mul_tau_mem_monomial_span τ CellAssignment x j k hk
  · have h := Submodule.smul_mem _ w (coordinate_mem_monomial_span τ CellAssignment x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem mono_eq_update_zero_mul_pow (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem exists_linear_reduction_of_quadratic {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : CellAssignment → ℂ}
    (hp : p ∈ monomialSpan4 τ CellAssignment x 1 1 S') (hp' : p' ∈ monomialSpan4 τ CellAssignment x 1 1 S') (hp'' : p'' ∈ monomialSpan4 τ CellAssignment x 1 1 S')
    (hrel : ∀ u : CellAssignment, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ monomialSpan4 τ CellAssignment x m m S', ∃ B ∈ monomialSpan4 τ CellAssignment x m m S',
      ∀ u : CellAssignment, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, one_mem_monomial_span τ CellAssignment x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', mul_mem_span2 τ CellAssignment x hB hp'', A * p + B * p',
      Submodule.add_mem _ (mul_mem_span2 τ CellAssignment x hA hp) (mul_mem_span2 τ CellAssignment x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem finrank_le_two_mul_of_map (V W : Submodule ℂ (CellAssignment → ℂ)) (c mulFun : CellAssignment → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ mulFun)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ mulFun)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ mulFun)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_le_sum_of_le_iSup {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (CellAssignment → ℂ)) :
    ∀ V : Submodule ℂ (CellAssignment → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem finrank_le_pow_mul (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (monomialSpan4 τ CellAssignment x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (CellAssignment → ℂ) := fun a =>
    (monomialSpan4 τ CellAssignment x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : CellAssignment => ∏ k, τ u k ^ a k))
  have hle : monomialSpan4 τ CellAssignment x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, hAEq9, rfl⟩
    have hMemA : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (hAEq9 k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem hMemA ?_)
    refine ⟨fun u : CellAssignment => mono τ x β 0 (u : ℂ),
      mono_mem_monomial_span τ CellAssignment x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (monomialSpan4 τ CellAssignment x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_le_sum_of_le_iSup CellAssignment A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem int_linear_relation_eq_zero_of_im_pos (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have hImZero : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 hImZero with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end ModularUnlikelyIntersections.H.SpanDimension

namespace ModularUnlikelyIntersections.H

open ModularUnlikelyIntersections.H.SpanDimension

theorem quadratic_dim_holds : quadraticExtensionDim := by
  intro n τ CellAssignment x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', hP, hrel⟩ := hq
  refine finrank_le_two_mul_of_map CellAssignment _ (monomialSpan4 τ CellAssignment x (D + E) (2 * E) S') (p ^ E) (fun u : CellAssignment => τ u v)
    (fun u => pow_ne_zero _ (hP u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, hAEq9, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_linear_reduction_of_quadratic τ CellAssignment x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := hAEq9 v
  set g' : CellAssignment → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have hMemG : g' ∈ monomialSpan4 τ CellAssignment x D E S' := by
    refine mono_mem_monomial_span τ CellAssignment x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact hAEq9 k
  have hPow := pow_mem_monomial_span τ CellAssignment x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ monomialSpan4 τ CellAssignment x (D + E) (2 * E) S' :=
    mem_span_congr τ CellAssignment x (mul_mem_span2 τ CellAssignment x (mul_mem_span2 τ CellAssignment x hMemG hPow) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ monomialSpan4 τ CellAssignment x (D + E) (2 * E) S' :=
    mem_span_congr τ CellAssignment x (mul_mem_span2 τ CellAssignment x (mul_mem_span2 τ CellAssignment x hMemG hPow) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : CellAssignment => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : CellAssignment => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [mono_eq_update_zero_mul_pow τ x β a v]
    have hPowSplit : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hPowSplit]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem quadratic_relation_holds : quadraticRelationExists := by
  intro n τ CellAssignment x s i k v S' hv hImZero hrel hRelAux hk hi
  have hEntryMem : ∀ a b : Fin 2, (fun u : CellAssignment => ((blockMatrix2 s (x u) a b : ℤ) : ℂ)) ∈ monomialSpan4 τ CellAssignment x 1 1 S' :=
    fun a b => coordinate_mem_monomial_span τ CellAssignment x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have hConstantCase : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ CellAssignment, τ u w = c) →
      (fun u : CellAssignment => ((blockMatrix2 s (x u) a b : ℤ) : ℂ) * τ u w) ∈ monomialSpan4 τ CellAssignment x 1 1 S' :=
    fun a b w hw => coord_mul_tau_mem τ CellAssignment x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have hVI : v = i := by rcases hv with h | h <;> exact h
    subst hVI
    refine ⟨fun u : CellAssignment => ((blockMatrix2 s (x u) 1 0 : ℤ) : ℂ),
      fun u : CellAssignment => ((blockMatrix2 s (x u) 0 0 : ℤ) : ℂ) - ((blockMatrix2 s (x u) 1 1 : ℤ) : ℂ),
      fun u : CellAssignment => ((blockMatrix2 s (x u) 0 1 : ℤ) : ℂ), hEntryMem 1 0, Submodule.sub_mem _ (hEntryMem 0 0) (hEntryMem 1 1),
      hEntryMem 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have hEntryZero : ((blockMatrix2 s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : blockMatrix2 s (x u) 1 0 = 0 := by exact_mod_cast hEntryZero
      rw [hEntryZero] at hr
      have h' : ((blockMatrix2 s (x u) 0 0 - blockMatrix2 s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((blockMatrix2 s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨bZero, hb⟩ := int_linear_relation_eq_zero_of_im_pos _ _ _ (hImZero u u.2).1 h'
      apply hRelAux rfl u u.2
      refine ⟨blockMatrix2 s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases hv with rfl | rfl
    ·
      have hIk := hi hik rfl
      refine ⟨(fun u : CellAssignment => ((blockMatrix2 s (x u) 0 0 : ℤ) : ℂ)) - (fun u : CellAssignment => ((blockMatrix2 s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : CellAssignment => ((blockMatrix2 s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : CellAssignment => ((blockMatrix2 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (hEntryMem 0 0) (hConstantCase 1 0 k hIk),
        Submodule.sub_mem _ (hConstantCase 1 1 k hIk) (hEntryMem 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-blockMatrix2 s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((blockMatrix2 s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := int_linear_relation_eq_zero_of_im_pos _ _ _ (hImZero u u.2).2 h'
        have hDet19 := (hrel u u.2).1
        rw [Matrix.det_fin_two] at hDet19
        have hc' : blockMatrix2 s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at hDet19
        simp at hDet19
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : CellAssignment => ((blockMatrix2 s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : CellAssignment => ((blockMatrix2 s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : CellAssignment => ((blockMatrix2 s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : CellAssignment => ((blockMatrix2 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (hConstantCase 1 0 i hic) (hEntryMem 1 1),
        Submodule.add_mem _ (hConstantCase 0 0 i hic) (hEntryMem 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := int_linear_relation_eq_zero_of_im_pos _ _ _ (hImZero u u.2).1 h0
        have hDet19 := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at hDet19
        simp at hDet19
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end ModularUnlikelyIntersections.H
