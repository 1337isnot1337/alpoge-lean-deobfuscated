/- Reading edition
Defines an ultrapower scaling context over the algebraic closure of ℚ, scaled ultralimits,
ultralimit heights, and specialization maps, then transfers global valuation inequalities
from finite and infinite places to representative and ultralimit height bounds.
-/

import P.AdditionalResults.A.AdjustedLocalBoundsForAbsoluteHeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

structure InfiniteDepthScaling : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  first_supplement_of_conjugation : Tendsto J U atTop

namespace InfiniteDepthScaling
variable (σ : InfiniteDepthScaling) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) Qbar
instance : Algebra Qbar σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I Qbar)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap Qbar σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => Qbar) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => Qbar) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → Qbar := Quotient.out a
def ultralimitFiltration (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def indicatorWeight (a : ι → σ.Q) : ℝ≥0∞ := σ.ultralimitFiltration fun i => algebraicTupleLogHeight fun j => σ.rep (a j) i
def scaledBadPlaceMass (a : σ.Q) : ℝ≥0∞ := σ.ultralimitFiltration fun i => badPlaceMass (σ.rep a i)
def HasDegreeBound2 (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def Small2 (a : σ.Q) : Prop := (∃ D, σ.HasDegreeBound2 a D) ∧ σ.scaledBadPlaceMass a = 0 ∧ σ.indicatorWeight ![1, a] ≠ ⊤

structure CoordinateFamily (Ω : Type) [Field Ω] [Algebra Qbar Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  algebraMap_mem_center : Over Qbar O
  const : ∀ c, φ ⟨_, algebraMap_mem_center c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def CoordinateFamily.val {σ : InfiniteDepthScaling} {Ω : Type} [Field Ω] [Algebra Qbar Ω] (e : σ.CoordinateFamily Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem coe_rep (a : σ.Q) : ((σ.rep a : σ.I → Qbar) : σ.Q) = a := Quotient.out_eq' a
theorem rep_coe (f : σ.I → Qbar) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.coe_rep _)
theorem eq_iff_eventually_rep_eq {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.coe_rep a).symm.trans ((Germ.coe_eq.2 h).trans (σ.coe_rep b))⟩
theorem eventually_rep_eq_of_eq_coe {a : σ.Q} {f : σ.I → Qbar} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.rep_coe f
theorem eventually_rep_one : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.rep_coe fun _ => 1
theorem zero_represents_zero : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.rep_coe fun _ => 0
theorem represents_const (c : Qbar) : ∀ᶠ i in σ.U, σ.rep (algebraMap Qbar σ.Q c) i = c := σ.rep_coe fun _ => c
theorem represents_add (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.eventually_rep_eq_of_eq_coe (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, coe_rep, coe_rep])
theorem represents_real_smul (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.eventually_rep_eq_of_eq_coe (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, coe_rep, coe_rep])
theorem eventually_rep_inv (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.eventually_rep_eq_of_eq_coe (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, coe_rep])
theorem eventually_rep_pow (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.eventually_rep_eq_of_eq_coe (f := σ.rep a ^ n) (by rw [Germ.coe_pow, coe_rep])
theorem eventually_rep_eq_zero_iff (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.zero_represents_zero.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.coe_rep a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem eventually_rep_ne_zero_of_ne_zero {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.eventually_rep_eq_zero_iff (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem eventually_rep_aeval3 {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ Qbar) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.represents_const c
  | add p q hp hq => filter_upwards [hp, hq, σ.represents_add (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.represents_real_smul (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem eventually_rep_field_ops (a b : σ.Q) (c : Qbar) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap Qbar σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.represents_add a b).and ((σ.represents_real_smul a b).and ((σ.eventually_rep_inv a).and
    ((σ.eventually_rep_pow a n).and ((σ.represents_const c).and (σ.eventually_rep_eq_zero_iff a)))))
theorem exists_polynomial_rep (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial Qbar, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → Qbar), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.coe_rep _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → Qbar)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => Qbar) i)).eval (σ.rep a i) := fun P a =>
    (σ.eventually_rep_eq_of_eq_coe (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.coe_rep a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => Qbar) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => Qbar) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.eventually_rep_eq_zero_iff (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => Qbar) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => Qbar) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem diagonal2 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.first_supplement_of_conjugation.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def scaledUltralimit (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem tendsto_scaled_ultralimit (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.scaledUltralimit f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [scaledUltralimit, h.limsup_eq]
theorem ultralimit_eq_scaled_ultralimit_of_real (f : σ.I → ℝ) : σ.ultralimitFiltration f = σ.scaledUltralimit fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.first_supplement_of_conjugation.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem scaled_ultralimit_le_of_eventually {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.scaledUltralimit f ≤ σ.scaledUltralimit g := le_of_tendsto_of_tendsto (σ.tendsto_scaled_ultralimit f) (σ.tendsto_scaled_ultralimit g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem scaled_ultralimit_add2 (f g : σ.I → ℝ≥0∞) : σ.scaledUltralimit (fun i => f i + g i) = σ.scaledUltralimit f + σ.scaledUltralimit g := tendsto_nhds_unique (σ.tendsto_scaled_ultralimit _)
  (by simpa only [ENNReal.add_div] using (σ.tendsto_scaled_ultralimit f).add (σ.tendsto_scaled_ultralimit g))
theorem scaled_ultralimit_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.scaledUltralimit (fun i => c * f i) = c * σ.scaledUltralimit f := tendsto_nhds_unique (σ.tendsto_scaled_ultralimit _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.tendsto_scaled_ultralimit f) (.inr hc))
theorem scaled_ultralimit_const_eq_zero {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.scaledUltralimit (fun _ => c) = 0 := tendsto_nhds_unique (σ.tendsto_scaled_ultralimit _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.first_supplement_of_conjugation) (.inr hc))
theorem mul_ultralimit_le_of_eventually_le_add {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.ultralimitFiltration f ≤ ENNReal.ofReal q * σ.ultralimitFiltration g := by
  rw [ultralimit_eq_scaled_ultralimit_of_real, ultralimit_eq_scaled_ultralimit_of_real, ← σ.scaled_ultralimit_const_mul ofReal_ne_top, ← σ.scaled_ultralimit_const_mul ofReal_ne_top, ← add_zero (σ.scaledUltralimit fun i => .ofReal q * _),
    ← σ.scaled_ultralimit_const_eq_zero (c := .ofReal C) ofReal_ne_top, ← scaled_ultralimit_add2]
  refine σ.scaled_ultralimit_le_of_eventually (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem ultralimit_add_le (f g : σ.I → ℝ) : σ.ultralimitFiltration (fun i => f i + g i) ≤ σ.ultralimitFiltration f + σ.ultralimitFiltration g := by
  rw [ultralimit_eq_scaled_ultralimit_of_real, ultralimit_eq_scaled_ultralimit_of_real, ultralimit_eq_scaled_ultralimit_of_real, ← scaled_ultralimit_add2]
  exact σ.scaled_ultralimit_le_of_eventually (.of_forall fun i => ofReal_add_le)
theorem ultralimit_scale_eq_one : σ.ultralimitFiltration σ.J = 1 := (limsup_congr ((σ.first_supplement_of_conjugation.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem eventually_le_of_ultralimit_lt {f : σ.I → ℝ} {c : ℝ} (h : σ.ultralimitFiltration f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.first_supplement_of_conjugation.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem ultraproduct_congr {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.ultralimitFiltration f = σ.ultralimitFiltration g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem eventually_affine_height_smul (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, algebraicTupleLogHeight (fun j => σ.rep ((c • a) j) i) = algebraicTupleLogHeight fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.represents_real_smul c (a j)).and (σ.eventually_rep_eq_zero_iff c)).mono fun _ h =>
    (congrArg algebraicTupleLogHeight (funext h.1)).trans (affineHeight_smul3 _ (mt h.2.1 hc))
theorem height_smul_of_ne_zero2 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.indicatorWeight (c • a) = σ.indicatorWeight a := σ.ultraproduct_congr (σ.eventually_affine_height_smul a hc)
theorem ultralimit_height_outer_mul {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.indicatorWeight (fun p : ι × ι' => a p.1 * b p.2) = σ.indicatorWeight a + σ.indicatorWeight b := by
  rw [indicatorWeight, σ.ultraproduct_congr (((eventually_all.2 fun p : ι × ι' => σ.represents_real_smul (a p.1) (b p.2)).and ((σ.eventually_rep_ne_zero_of_ne_zero ha).and
    (σ.eventually_rep_ne_zero_of_ne_zero hb))).mono fun _ h => (congrArg algebraicTupleLogHeight (funext h.1)).trans (affineHeight_mul_outer h.2.1 h.2.2)), indicatorWeight, indicatorWeight, ultralimit_eq_scaled_ultralimit_of_real, ultralimit_eq_scaled_ultralimit_of_real, ultralimit_eq_scaled_ultralimit_of_real,
    ← scaled_ultralimit_add2]
  simp only [ofReal_add (normalized_log_height_nonneg3 _) (normalized_log_height_nonneg3 _)]
theorem ultralimit_height_const (c : σ.Q) : σ.indicatorWeight (fun _ : ι => c) = 0 := by simp [indicatorWeight, ultralimitFiltration, affineHeight_const]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem valuation_le_sup_valuation (i : ι) : O.valuation (a i) ≤ maxValuation2 O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem exists_option_eq_sup_valuation : ∃ o : Option ι, maxValuation2 O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [maxValuation2]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem map_sup_valuation_le (f : O.ValueGroup → O.ValueGroup) (hAtZero3 : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (maxValuation2 O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := exists_option_eq_sup_valuation O a <;> rw [e]
  exacts [by simp [hAtZero3], h j]
theorem sup_valuation_smul (g : Ω) (a : ι → Ω) : maxValuation2 O (g • a) = O.valuation g * maxValuation2 O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (valuation_le_sup_valuation O a i) _))
    (map_sup_valuation_le O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (valuation_le_sup_valuation O (g • a) i))
end
theorem exists_pow_tuple_valuation_height (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, maxValuation2 O b' = maxValuation2 O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, algebraicTupleLogHeight (fun j => σ.rep (b' j) i) = n * algebraicTupleLogHeight fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [maxValuation2], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [affineHeight_const]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (valuation_le_sup_valuation O b i) n)) (map_sup_valuation_le O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (valuation_le_sup_valuation O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.eventually_rep_pow (b j) n).mono fun i e => (congrArg algebraicTupleLogHeight (funext e)).trans (affineHeight_pow _ n)⟩

theorem exists_valuation_subring_of_bound (B : ℕ → σ.I → Qbar → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over Qbar O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra Qbar σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.represents_real_smul a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.represents_add a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.represents_const c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.eventually_rep_inv a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.represents_real_smul x y⁻¹).and (σ.eventually_rep_inv y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem exists_val_subring_of_finite_places (q : σ.I → NontrivialValuationSubring) : ∃ O : ValuationSubring σ.Q, Over Qbar O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_of_bound (fun N i a => 0 < N ∧ (N : Qbar) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (exists_int_matrix_multiple c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.zero_represents_zero.and (σ.eventually_rep_eq_zero_iff x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.eventually_rep_eq_zero_iff y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem exists_val_subring_of_infinite_places (v : σ.I → NumberField.InfinitePlace Qbar) : ∃ O : ValuationSubring σ.Q, Over Qbar O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_of_bound (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (HeightElimination.gen fun _ : Unit => c).F =>
        w ⟨c, HeightElimination.mem_gen2 (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ Qbar), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.zero_represents_zero.and (σ.eventually_rep_eq_zero_iff x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.eventually_rep_eq_zero_iff y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem exists_uniform_bound_of_sections {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.diagonal2 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem exists_uniform_bound_fintype (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over Qbar O → ∃ β, maxValuation2 O a ≤ O.valuation (x β) * maxValuation2 O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace Qbar, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : NontrivialValuationSubring, ∃ β,
        O.v N * maxValuation2 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * maxValuation2 O.1 fun j => σ.rep (b j) i := by
  have hDivMono : ∀ (O : NontrivialValuationSubring) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have hMulMono : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace Qbar) c (y : ι' → Qbar), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over Qbar O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (exists_option_eq_sup_valuation O b).imp fun o e j => (valuation_le_sup_valuation O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.exists_uniform_bound_of_sections (fun N i (v : NumberField.InfinitePlace Qbar) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => hMulMono (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.exists_val_subring_of_infinite_places v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.exists_uniform_bound_fintype (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => hMulMono (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => hMulMono N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.represents_real_smul (x β) (o.elim 0 b), σ.zero_represents_zero] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.exists_uniform_bound_of_sections (fun N i (O : NontrivialValuationSubring) => ∃ β,
      O.v N * maxValuation2 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * maxValuation2 O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => hDivMono O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.exists_val_subring_of_finite_places v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.exists_uniform_bound_fintype (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => hDivMono _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.represents_real_smul (x β) (o.elim 0 b), σ.zero_represents_zero] with i q e1 e0
      refine ⟨β, map_sup_valuation_le _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (valuation_le_sup_valuation _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    hMulMono (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => hDivMono O (dvd_mul_left N' N)⟩⟩
theorem eventually_height_le_of_valuations {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over Qbar O → O.valuation g * maxValuation2 O a ^ p ≤ maxValuation2 O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * algebraicTupleLogHeight (fun j => σ.rep (a j) i) ≤ q * algebraicTupleLogHeight (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.exists_pow_tuple_valuation_height a p
  obtain ⟨τ', _, b', hbHeight, -, hbVal⟩ := σ.exists_pow_tuple_valuation_height b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [sup_valuation_smul, a1, hbHeight, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, hbVal, σ.eventually_affine_height_smul a' hg, σ.eventually_rep_ne_zero_of_ne_zero (smul_ne_zero hg (a2 ha)), σ.eventually_rep_one] with i t e1 e2 hMulLe63 n hEvalEq58
  have := absolute_height_le_of_local_bounds (b := fun j => σ.rep (b' j) i) n hasAdjustedPlaceBound_one 0 0 N hN (by simpa only [hEvalEq58, pow_zero] using t.1)
    (by simpa only [hEvalEq58, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (normalized_log_height_nonneg3 _) (by positivity)), hMulLe63, e1, e2] at this
theorem mul_height_le_of_valuation_bound2 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over Qbar O → O.valuation g * maxValuation2 O a ^ p ≤ maxValuation2 O b ^ q) :
    p * σ.indicatorWeight a ≤ q * σ.indicatorWeight b := (σ.eventually_height_le_of_valuations a b ha p q hg h).elim fun _ h => by
  have := σ.mul_ultralimit_le_of_eventually_le_add p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra Qbar Ω] (e : σ.CoordinateFamily Ω)
theorem CoordinateFamily.val_coe (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem CoordinateFamily.val_mul56 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.val_coe (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.val_coe, ← e.val_coe]))
theorem CoordinateFamily.val_add24 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.val_coe (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.val_coe, ← e.val_coe]))
theorem CoordinateFamily.val_pow2 {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.val_coe (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.val_coe]))
theorem CoordinateFamily.val_algebra_map3 (c : Qbar) : e.val (algebraMap Qbar Ω c) = algebraMap Qbar σ.Q c :=
  (e.val_coe ⟨_, e.algebraMap_mem_center c⟩).trans (e.const c)
theorem CoordinateFamily.val_ne_zero_iff_valuation_eq_one {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.val_coe ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem CoordinateFamily.inv_mem_and_val_inv_of_valuation_eq_one {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.val_mul56 m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.val_coe 1).trans (map_one _)
theorem CoordinateFamily.val_ops_of_mem {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : Qbar) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap Qbar σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.val_add24 ha hb, e.val_mul56 ha hb, by rw [Algebra.smul_def, e.val_mul56 (e.algebraMap_mem_center c) ha, e.val_algebra_map3], e.val_ne_zero_iff_valuation_eq_one ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.inv_mem_and_val_inv_of_valuation_eq_one h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.val_mul56 ha (pow_mem hb n), e.val_pow2 hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.val_mul56 ha (pow_mem m n), e.val_pow2 m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem CoordinateFamily.aeval_mem_and_val_aeval32 {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ Qbar) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.algebraMap_mem_center c, e.val_algebra_map3 c⟩
  | add p q hp hq => rw [map_add, map_add, e.val_add24 hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.val_mul56 hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem CoordinateFamily.exists_complex_curve_evaluation (E : IntermediateField Qbar Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[Qbar] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.val_coe ⟨a, h a a.2⟩).symm⟩
theorem CoordinateFamily.comp (O : ValuationSubring σ.Q) (hO : Over Qbar O) : ∃ O' : ValuationSubring Ω, Over Qbar O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.val_coe b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.val_coe ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.inv_mem_and_val_inv_of_valuation_eq_one ((e.val_ne_zero_iff_valuation_eq_one ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.algebraMap_mem_center c, e.val_algebra_map3 c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.inv_mem_and_val_inv_of_valuation_eq_one hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.val_ne_zero_iff_valuation_eq_one ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.val_mul56 ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end InfiniteDepthScaling

end
end BoundContext
