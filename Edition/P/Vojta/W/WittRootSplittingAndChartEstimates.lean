/- Reading edition
Proves splitting with distinct residues for monic Witt polynomials with separable
reduction and establishes auxiliary results on coordinate weights, root derivatives and
absolute values.
-/

import P.Vojta.T.TeichmullerClearingAndRootSummation
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.Arithmetic.W.WittCompletenessAndInfinitePlaceBounds

section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

variable {γ ι : Type}

theorem comp_evalParamsVars {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (evalParamsVars c x) = evalParamsVars (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [evalParamsVars]) fun i => by cases i <;> simp [evalParamsVars]

theorem vanishesOnIdeal_comp {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : VanishesOnIdeal I c) : VanishesOnIdeal I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem eval_monic_ne_zero_of_injective (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : CoordinateFamily p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (evalParamsVars (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoordPolynomial K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoordPolynomial K fun _ : ι => n := evalParamsVars (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoordPolynomial K (fun _ : ι => n) →ₐ[K] Polynomial (CoordPolynomial K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalParamsVars]) fun i => ?_
    rcases i with g | l
    · simp [h, evalParamsVars, φ]
    · have hNonzero : (⟨(e l, 0), hn⟩ : CoordIndex fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : CoordIndex fun _ : ι => n => w.1.1) h')
      simp only [h, evalParamsVars, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNonzero)
  have hQ : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNonzero : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have hRealization : (ev K (fun _ : ι => n) x : CoordPolynomial K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (evalParamsVars (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalParamsVars]) fun i => ?_
      rcases i with g | l
      · simp [h, evalParamsVars, ev]
      · simp only [h, evalParamsVars, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← hRealization]
  exact (map_ne_zero_iff _ hx).2 hNonzero

def someIdx {ζ : Type} (n : ℕ) (v : CoordIndex fun _ : ζ => n) : CoordIndex fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem someIdx_injective {ζ : Type} (n : ℕ) : Function.Injective (someIdx (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [someIdx, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem rename_some_mem_weightAtMost (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : CoordPolynomial K fun _ : ζ => n} (hR : R ∈ weightAtMost p _ K 1 k) :
        MvPolynomial.rename (someIdx n) R ∈ weightAtMost p _ K 1 k := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (someIdx_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_weightAtMost_iff.1 hR a ha)
  rw [indexWeight, indexWeight, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (someIdx_injective n)]
  rfl

theorem pow_pred_mul_div_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem X_pow_mem_weightAtMost_one2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoordPolynomial K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weightAtMost p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : CoordPolynomial K fun _ : ζ => n) ∈ weightAtMost p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
    rw [mem_exactWeight_iff.1 (WeightBounds.X_mem_exactWeight (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [coordWeight]
  have := pow_mem_weight_le h1 (p ^ (n - 1))
  rwa [pow_pred_mul_div_pow p hn] at this

theorem scaled_expansion_div_unit {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hDataZ : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hDataZ j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem lossWeight_coeff_zero_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (lossWeight ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (lossWeight ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (lossWeight ε i) = _
    rw [lossWeight, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end ArithmeticCore.V.PeriodRepresentation

end

end

section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory ArithmeticCore.V Polynomial NumberField

theorem coeff_X_sub_one_mul_X_pow {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem aeval_loss_weight_at_neg_one_eq_one {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : RepresentsLossWeightPowerSum E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeff_X_sub_one_mul_X_pow]
  have h0 : lossWeight ε 0 = 1 := by
    rw [lossWeight, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, lossWeight ε i.succ = 0 := fun i => by
    simp [lossWeight, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finite_place_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem infinite_place_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

end ArithmeticCore.V.PeriodRepresentation

end

end

section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open Polynomial

namespace WittSplittingOfSeparableReduction

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem eval_coeff_zero_eq_eval_map_constant_coeff (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem exists_witt_root_of_simple_root [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := ArithmeticCore.WittAdicLifting.importedComplete p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), ArithmeticCore.WittAdicLifting.p_pow_dvd_iff_coeff_zero2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, hRoot⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, eval_coeff_zero_eq_eval_map_constant_coeff, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [eval_coeff_zero_eq_eval_map_constant_coeff, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 hRoot
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end WittSplittingOfSeparableReduction

theorem witt_splitting_of_separable_reduction : WittSplittingOfSeparableReduction := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have hDegEq : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      hDegEq]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have hLift : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine WittSplittingOfSeparableReduction.exists_witt_root_of_simple_root W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ hThetaPos using hLift
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [hThetaPos] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have hInj : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hInj Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have hRootsCard : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW hRootsCard]
  rw [← heq, Multiset.map_map]
  rfl

end ArithmeticCore.V.PeriodRepresentation

end

end
