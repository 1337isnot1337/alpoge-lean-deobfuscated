/- Reading edition
Defines evaluation of finitely supported coefficient families at Witt points, proves
linearity and naturality, evaluates scaled and shifted polynomial families, and shows a
family is determined by all its evaluations over the closure.
-/

module

public import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.TraceForm2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev evalMonomial (ξ : WittPolynomials.CoordinateFamily p ι K) (I : WittPolynomials.WittMultiIndex dep) : K :=
  WittPolynomials.ev K dep ξ (monomial I 1)

def evalCoeffs (ξ : WittPolynomials.CoordinateFamily p ι K) : (WittPolynomials.WittMultiIndex dep →₀ V) →ₗ[K] V :=
  Finsupp.lsum K fun I => evalMonomial ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem eval_coeffs_eq_sum (ξ : WittPolynomials.CoordinateFamily p ι K) (x : WittPolynomials.WittMultiIndex dep →₀ V) :
    evalCoeffs ξ x = x.sum fun I v => evalMonomial ξ I • v := rfl

omit [Fact p.Prime] in
theorem eval_coeffs_single (ξ : WittPolynomials.CoordinateFamily p ι K) (I : WittPolynomials.WittMultiIndex dep) (v : V) :
    evalCoeffs ξ (Finsupp.single I v) = evalMonomial ξ I • v := by
  rw [eval_coeffs_eq_sum, Finsupp.sum_single_index]
  exact smul_zero _

omit [Fact p.Prime] in
theorem eval_coeffs_on_finset (ξ : WittPolynomials.CoordinateFamily p ι K) (s : Finset (WittPolynomials.WittMultiIndex dep))
    (f : WittPolynomials.WittMultiIndex dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    evalCoeffs ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, evalMonomial ξ I • f I := by
  rw [eval_coeffs_eq_sum, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem map_eval_coeffs (φ : V →ₗ[K] V') (ξ : WittPolynomials.CoordinateFamily p ι K)
    (x : WittPolynomials.WittMultiIndex dep →₀ V) :
    φ (evalCoeffs ξ x) = evalCoeffs ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [eval_coeffs_eq_sum, eval_coeffs_eq_sum, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem map_eval_coeffs_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.WittMultiIndex dep →₀ V'}
    (h : ∀ I, φ (x I) ∈ N) (ξ : WittPolynomials.CoordinateFamily p ι K) : φ (evalCoeffs ξ x) ∈ N := by
  rw [eval_coeffs_eq_sum, map_finsuppSum]
  exact Submodule.sum_mem _ fun I _ => by simp only [map_smul]; exact N.smul_mem _ (h I)

theorem eval_coeffs_zero (x : WittPolynomials.WittMultiIndex dep →₀ V) :
    evalCoeffs (0 : WittPolynomials.CoordinateFamily p ι K) x = x 0 := by
  classical
  rw [eval_coeffs_eq_sum, Finsupp.sum_eq_single 0] <;>
    simp +contextual [evalMonomial, WittPolynomials.ev_zero4, constantCoeff_monomial]

def scaleChain (Q : WittPolynomials.CoordPolynomial K dep) (v : V) : WittPolynomials.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h =>
    mem_support_iff.2 (left_ne_zero_of_smul h)

theorem coeff_eq_coeff_smul (Q : WittPolynomials.CoordPolynomial K dep) (v : V) (I : WittPolynomials.WittMultiIndex dep) :
    scaleChain Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
private theorem ev_monomial (ξ : WittPolynomials.CoordinateFamily p ι K) (I : WittPolynomials.WittMultiIndex dep) (c : K) :
    WittPolynomials.ev K dep ξ (monomial I c) = c * evalMonomial ξ I := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul]

omit [Fact p.Prime] in
theorem eval_coeffs_poly_smul (ξ : WittPolynomials.CoordinateFamily p ι K) (Q : WittPolynomials.CoordPolynomial K dep) (v : V) :
    evalCoeffs ξ (scaleChain Q v) = WittPolynomials.ev K dep ξ Q • v := by
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  rw [scaleChain, eval_coeffs_on_finset]
  exact Finset.sum_congr rfl fun I _ => by rw [ev_monomial, smul_smul, mul_comm]

def shift (p : ℕ) [Fact p.Prime] (a : WittPolynomials.WittMultiIndex dep) (Q : WittPolynomials.CoordPolynomial K dep)
    (v : V) : WittPolynomials.WittMultiIndex dep →₀ WittPolynomials.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset (WittPolynomials.wittAdditionPullback p dep K Q).support
    (fun J => scaleChain (monomial a 1 * WittPolynomials.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [coeff_eq_coeff_smul, WittPolynomials.diff_eq_coeff_addition_pullback, h0])

theorem shift_apply (a J I : WittPolynomials.WittMultiIndex dep) (Q : WittPolynomials.CoordPolynomial K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittPolynomials.D p K J Q).coeff I • v := rfl

theorem eval_eval_coeffs_shift (ξ ε : WittPolynomials.CoordinateFamily p ι K) (a : WittPolynomials.WittMultiIndex dep)
    (Q : WittPolynomials.CoordPolynomial K dep) (v : V) :
    evalCoeffs ξ (evalCoeffs ε (shift p a Q v)) = (evalMonomial ξ a * WittPolynomials.ev K dep (ξ + ε) Q) • v := by
  rw [shift, eval_coeffs_on_finset, map_sum, WittPolynomials.ev_add_taylor ξ ε Q subset_rfl, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, eval_coeffs_poly_smul, map_mul, smul_smul]
  simp only [evalMonomial]
  ring_nf

omit [Fact p.Prime] in
theorem slot_degree_add [DecidableEq ι] (a b : WittPolynomials.WittMultiIndex dep) :
    WittPolynomials.slotDegree p (a + b) = WittPolynomials.slotDegree p a + WittPolynomials.slotDegree p b := by
  funext l
  exact map_add _ a b

theorem slot_degree_sum_of_shift_ne_zero [DecidableEq ι] {a b J I : WittPolynomials.WittMultiIndex dep} {v : V}
    (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittPolynomials.slotDegree p a + WittPolynomials.slotDegree p b =
      WittPolynomials.slotDegree p I + WittPolynomials.slotDegree p J := by
  rw [shift_apply] at h
  obtain ⟨a', ha', c, hc, rfl⟩ :=
    Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 (left_ne_zero_of_smul h)))
  obtain ⟨b', hb', hb⟩ := WittPolynomials.slot_degree_of_mem_diff_support hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hb')] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), hb, slot_degree_add, add_assoc]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero_of_eval_eq_zero {Q : WittPolynomials.CoordPolynomial K dep}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p ι K, WittPolynomials.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← h fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0,
    WittPolynomials.ev]
  show eval x Q = eval _ Q
  congr 2
  funext v
  simp [v.2]
  rfl

omit [Fact p.Prime] in
theorem map_coeff_eq_zero_of_eval (φ : V →ₗ[K] V') {x : WittPolynomials.WittMultiIndex dep →₀ V}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p ι K, φ (evalCoeffs ξ x) = 0) (I : WittPolynomials.WittMultiIndex dep) :
    φ (x I) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ => ?_
  by_cases hI : I ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
  have hP := eq_zero_of_eval_eq_zero (p := p) (Q := ∑ L ∈ x.support, monomial L (ℓ (φ (x L)))) fun ξ => by
    have := congrArg ℓ (h ξ)
    rw [eval_coeffs_eq_sum, map_finsuppSum, map_finsuppSum, map_zero, Finsupp.sum] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun L _ => by
      rw [ev_monomial, map_smul, map_smul, smul_eq_mul, mul_comm]
  simpa [coeff_sum, coeff_monomial, hI] using congrArg (fun P => P.coeff I) hP

omit [Fact p.Prime] in
theorem map_coeff_mem_of_eval_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.WittMultiIndex dep →₀ V'}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p ι K, φ (evalCoeffs ξ x) ∈ N) (I : WittPolynomials.WittMultiIndex dep) :
    φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1
    (map_coeff_eq_zero_of_eval (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I)

omit [Fact p.Prime] in
theorem ext_of_eval_coeffs_eq {x y : WittPolynomials.WittMultiIndex dep →₀ V}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p ι K, evalCoeffs ξ x = evalCoeffs ξ y) : x = y := by
  ext I
  have := map_coeff_eq_zero_of_eval (p := p) (LinearMap.id : V →ₗ[K] V) (x := x - y)
    (fun ξ => by rw [LinearMap.id_apply, map_sub, h, sub_self]) I
  rwa [LinearMap.id_apply, Finsupp.sub_apply, sub_eq_zero] at this

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.TraceForm2
