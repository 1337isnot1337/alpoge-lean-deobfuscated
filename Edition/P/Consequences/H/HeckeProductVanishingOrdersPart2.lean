/- Reading edition
Computes vanishing orders of products of transformed j-differences by summing their
multiplicities weighted by the ramification orders of j.
-/

module
public import P.Consequences.H.HeckeProductFactorizationPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p} {ψ : ModMatrix p}
variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p} {R : ModMatrix p → ℍ → ℍ → ℂ}

open Classical in
noncomputable def jRamificationIndex (τ : ℍ) : ℕ := if modularJ τ = 0 then 3 else if modularJ τ = 1728 then 2 else 1

theorem j_ramification_index_eq_of_j_eq {τ τ' : ℍ} (h : modularJ τ = modularJ τ') : jRamificationIndex τ = jRamificationIndex τ' := by
  unfold jRamificationIndex; rw [h]

theorem analytic_order_j_sub_eq (hO : jRamificationOrder) (τ : ℍ) :
    analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) (τ : ℂ) = jRamificationIndex τ := by
  rw [hO τ]; unfold jRamificationIndex; split_ifs <;> simp

theorem analytic_at_j_sub (hO : jRamificationOrder) (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) (τ : ℂ) := by
  have h := analytic_order_j_sub_eq hO τ
  have hNonzero : analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) (τ : ℂ) ≠ 0 := by
    rw [h]; unfold jRamificationIndex; split_ifs <;> simp
  exact (analyticOrderAt_ne_zero.mp hNonzero).1

theorem AuxiliaryData.analytic_at_second_variable (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : AnalyticAt ℂ (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.pos.2.ne'
  have hb : ∀ i, AnalyticAt ℂ (fun z : ℂ => b i (ofComplex z)) (τ₂ : ℂ) := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos)
  have key : (fun z : ℂ => R ψ τ₁ (ofComplex z)) = fun z : ℂ =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', ((m ψ i i' : ℂ) * b i τ₁) * b i' (ofComplex z) := by
    funext z
    rw [← h.tensor ψ τ₁ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [key]
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

theorem analytic_order_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have hProdBound : (fun z => ∏ i ∈ insert a s, f i z) = f a * fun z => ∏ i ∈ s, f i z := by
      funext z; simp [Finset.prod_insert ha]
    rw [hProdBound, analyticOrderAt_mul (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_prod _ fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem analytic_order_hecke_j_difference (hO : jRamificationOrder) (τ₁ τ₂ : ℍ) {a b d : ℕ} (ha : 0 < a)
    (hd : 0 < d) :
    AnalyticAt ℂ (fun z : ℂ => modularJ τ₁ - modularJ (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
        (τ₂ : ℂ) ∧
      analyticOrderAt
          (fun z : ℂ => modularJ τ₁ - modularJ (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
          (τ₂ : ℂ) =
        ((if modularJ (ofComplex ((a * (τ₂ : ℂ) + b) / d)) = modularJ τ₁ then jRamificationIndex τ₁ else 0 : ℕ) :
          ℕ∞) := by
  set L : ℂ → ℂ := fun z => ((a : ℂ) * z + b) / d with hL
  have hDep2 : (a : ℂ) / d ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hd.ne')
  have hLinearAux8 : L τ₂ = (((a : ℝ) / d : ℝ) : ℂ) * τ₂ + (((b : ℝ) / d : ℝ) : ℂ) := by
    simp only [hL]; push_cast; field_simp
  have hw : 0 < (L τ₂).im := by
    rw [hLinearAux8]; simp only [Complex.add_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, zero_mul]
    have : (0 : ℝ) < a / d := by positivity
    have := τ₂.im_pos
    simp only [UpperHalfPlane.coe_im] at *
    positivity
  set w₀ : ℍ := ⟨L τ₂, hw⟩ with hFactorEq3
  have hw₀ : ofComplex (L τ₂) = w₀ := ofComplex_apply_of_im_pos hw
  set φ : ℂ → ℂ := fun w => modularJ (ofComplex w) - modularJ τ₁ with hPhiEq4
  have hφ : AnalyticAt ℂ φ (L τ₂) := by
    have h1 := analytic_at_j_sub hO w₀
    have h2 : φ = fun w => (modularJ (ofComplex w) - modularJ w₀) + (modularJ w₀ - modularJ τ₁) := by
      funext w; simp only [φ]; ring
    rw [h2]; exact h1.add analyticAt_const
  have hLocal : HasDerivAt L ((a : ℂ) * 1 / d) (τ₂ : ℂ) :=
    (((hasDerivAt_id (τ₂ : ℂ)).const_mul (a : ℂ)).add_const (b : ℂ)).div_const (d : ℂ)
  have haAux2 : AnalyticAt ℂ L (τ₂ : ℂ) := by fun_prop
  have hRealization : (fun z : ℂ => modularJ τ₁ - modularJ (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
      =ᶠ[𝓝 (τ₂ : ℂ)] -(φ ∘ L) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
    have hz' : 0 < z.im := hz
    simp [φ, hL, ofComplex_apply_of_im_pos hz']
  refine ⟨((hφ.comp haAux2).neg).congr hRealization.symm, ?_⟩
  rw [analyticOrderAt_congr hRealization, analyticOrderAt_neg,
    analyticOrderAt_comp_of_deriv_ne_zero haAux2 (by rw [hLocal.deriv]; simpa using hDep2)]
  split_ifs with hj
  · have h2 : φ = fun w => modularJ (ofComplex w) - modularJ w₀ := by
      funext w; simp only [φ]; rw [← hw₀, hj]
    rw [h2, analytic_order_j_sub_eq hO w₀, j_ramification_index_eq_of_j_eq (hw₀ ▸ hj)]
  · refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
    simpa [φ, sub_eq_zero] using hj

theorem analytic_order_hecke_product (hO : jRamificationOrder) (τ₁ τ₂ : ℍ) {C : ℂ} (hC : C ≠ 0)
    (e : ℕ × ℕ × ℕ → ℕ) :
    analyticOrderAt (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
      (modularJ τ₁ - modularJ (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) =
      ((∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ heckeRepresentatives k, e x *
        (if modularJ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modularJ τ₁ then jRamificationIndex τ₁ else 0) :
          ℕ) : ℕ∞) := by
  have hpos : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ heckeRepresentatives k, 0 < x.1 ∧ 0 < x.2.2 := by
    intro k hk x hx
    simp only [heckeRepresentatives, Finset.mem_filter] at hx
    have hkBound5 := (Finset.mem_Icc.mp hk).1
    have h := hx.2.1
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩ <;>
      simp [h0] at h <;> omega
  have hfac := fun k hk x hx =>
    analytic_order_hecke_j_difference hO τ₁ τ₂ (b := x.2.1) (hpos k hk x hx).1 (hpos k hk x hx).2
  have hinner : ∀ k ∈ Finset.Icc 1 m₀, AnalyticAt ℂ (fun z : ℂ => ∏ x ∈ heckeRepresentatives k,
      (modularJ τ₁ - modularJ (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) := fun k hk =>
    Finset.analyticAt_fun_prod _ fun x hx => (hfac k hk x hx).1.pow _
  have hProdBound : (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
      (modularJ τ₁ - modularJ (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) =
      (fun _ => C) * fun z : ℂ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
      (modularJ τ₁ - modularJ (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x := rfl
  rw [hProdBound, analyticOrderAt_mul analyticAt_const (Finset.analyticAt_fun_prod _ hinner),
    analytic_order_finset_prod _ _ _ hinner]
  have hCNonneg : analyticOrderAt (fun _ : ℂ => C) (τ₂ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hC)
  rw [hCNonneg, zero_add, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [analytic_order_finset_prod (heckeRepresentatives k) (fun x (z : ℂ) =>
      (modularJ τ₁ - modularJ (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) _
      fun x hx => (hfac k hk x hx).1.pow _, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hp := analyticOrderAt_pow (hfac k hk x hx).1 (e x)
  rw [(hfac k hk x hx).2, nsmul_eq_mul] at hp
  rw [Nat.cast_mul]
  exact hp

theorem term_le_of_sum_le_and_lower_bounds {ι : Type*} (s : Finset ι) (o : ι → ℕ∞) (L : ι → ℕ) {i : ι}
    (hi : i ∈ s) (hL : ∀ j ∈ s, (L j : ℕ∞) ≤ o j)
    (hsum : ∑ j ∈ s, o j ≤ ((∑ j ∈ s, L j : ℕ) : ℕ∞)) : o i ≤ L i := by
  classical
  rw [← Finset.add_sum_erase s o hi, ← Finset.add_sum_erase s L hi, Nat.cast_add] at hsum
  have h2 : ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤ ∑ j ∈ s.erase i, o j := by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum fun j hj => hL j (Finset.mem_of_mem_erase hj)
  have h3 : o i + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤
      (L i : ℕ∞) + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) :=
    le_trans (by gcongr) hsum
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h3

end ArithmeticResults
