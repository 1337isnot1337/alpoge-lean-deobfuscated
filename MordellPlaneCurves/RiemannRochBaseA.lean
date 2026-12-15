import Mathlib.RingTheory.DedekindDomain.Different
import MordellPlaneCurves.LocalSeriesCore

/-!
# Trace integrality, pole reduction via logarithmic/exact derivatives, and trace commutation

Standalone reading translation of project 11 Riemann–Roch base modules:
- `P.M31543` (lines 1–99): integrality of `Algebra.trace k⟮x⟯ F h` from local valuation bounds
- `P.M31357` (lines 1–121): reducing simple poles (`exp 1` to `1`) via logarithmic derivatives
- `P.M63651` (lines 1–86): reducing higher-order poles (`exp M` to `exp (M - 1)`) via exact
  derivatives
- `P.M74426` (lines 1–196): commutation of `Algebra.trace` with `dualDerivation` and logarithmic
  derivative identity `Tr(df / f) = d(N f) / N f`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open _root_.MordellPlaneCurvesReading.FunctionField IntermediateField Polynomial
open scoped WithZero

-- Project 11 · P.M31543 · lines 10–99
section TraceIntegrality

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M31543 · w217945
/-- Integrality of `Algebra.trace k⟮x⟯ F h` at `b` when `h * du w` is integral on the fiber over
`b`. -/
theorem trace_integral_of_val_mul_deriv_le_one {x : F} [HasParameter k k⟮x⟯] (w : k⟮x⟯)
    (_hwK : isSeparatingParameter k w) (hwF : isSeparatingParameter k (w : F)) (b : Place k k⟮x⟯)
    (hb : b.ord w = 1) (h : F)
    (hh : ∀ Q : Place k F,
      (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).placeMap Q = b →
      Q.1 (h * dualDerivation k Q.u (w : F)) ≤ 1) :
    b.1 (Algebra.trace k⟮x⟯ F h) ≤ 1 := by
  classical
  clear _hwK
  change ∀ Q : Place k F, (adjoinSimpleMorphism x).placeMap Q = b → _ at hh
  set m := adjoinSimpleMorphism (k := k) x
  set S := (m.finite_preimage b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.placeMap Q = b := (m.finite_preimage b).mem_toFinset
  obtain ⟨c, hc⟩ : ∃ c : Place k F → k, Set.InjOn c S := by
    let ι := Infinite.natEmbedding k
    refine ⟨fun Q => if h : Q ∈ S then ι (S.equivFin ⟨Q, h⟩) else 0, fun Q hQ Q' hQ' e => ?_⟩
    simp only [Finset.mem_coe] at hQ hQ'
    simp only [hQ, hQ', ↓reduceDIte] at e
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext (ι.injective e)))
  obtain ⟨y, hy⟩ := approx S (fun Q => algebraMap k F (c Q)) fun _ => -1
  have hy' : ∀ Q, m.placeMap Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1) :=
    fun Q hQ => hy Q (hS.2 hQ)
  obtain ⟨hG, hGdeg⟩ := minpoly_integral_and_natDegree_eq_degree b hc hy'
  have htop := adjoin_eq_top_of_distinct_uniformizers b hc hy'
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_induced_algebra m
  have : Algebra.IsSeparable k⟮x⟯ F := by
    have hle : k⟮(w : F)⟯ ≤ k⟮x⟯ := IntermediateField.adjoin_simple_le_iff.2 w.2
    let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower k⟮(w : F)⟯ k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
    have := hwF.2
    exact Algebra.isSeparable_tower_top_of_isSeparable k⟮(w : F)⟯ k⟮x⟯ F
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  set g' := aeval y (derivative G)
  have hg0 : g' ≠ 0 := (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero
    (minpoly.aeval _ _)
  have hreg : ∀ Q, m.placeMap Q = b → Q.1 (g' * h) ≤ 1 := fun Q hQ => by
    have hu := uniformizer_is_separating Q
    have hδ : dualDerivation k Q.u ≠ 0 := fun e => by
      have := deriv_self_of_separating hu
      rw [e] at this
      simp at this
    have hyc : Q.ord (y - algebraMap k F (c Q)) = 1 := by
      rw [ord_eq_neg_of_valuation_eq_exp (hy' Q hQ)]
      rfl
    have hduy : Q.1 (dualDerivation k Q.u y) = 1 := by
      have := (deriv_uniformizer_ne_zero_and_val_eq hδ Q hyc).2
      rwa [map_sub, Derivation.map_algebraMap, sub_zero, deriv_self_of_separating hu, map_one]
        at this
    have key := val_aeval_derivative_mul_deriv_le hwF Q (by rw [hQ]; exact hb) (p := G)
      (by rw [hQ]; exact hG) (val_le_one_on_fiber b hy' Q hQ) (minpoly.aeval _ _)
    rw [map_mul, hduy, mul_one] at key
    calc Q.1 (g' * h) = Q.1 g' * Q.1 h := map_mul _ _ _
      _ ≤ Q.1 (dualDerivation k Q.u (w : F)) * Q.1 h := mul_le_mul' key le_rfl
      _ = Q.1 (h * dualDerivation k Q.u (w : F)) := by rw [map_mul, mul_comm]
      _ ≤ 1 := hh Q hQ
  set O := b.1.valuationSubring
  let : Algebra O F := ((algebraMap k⟮x⟯ F).comp (algebraMap O k⟮x⟯)).toAlgebra
  have : IsScalarTower O k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
  have hlift : ∀ p : k⟮x⟯[X], (∀ i, b.1 (p.coeff i) ≤ 1) → p ∈ lifts (algebraMap O k⟮x⟯) :=
    fun p hp => (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic (hlift G hG) (minpoly.monic hyi)
  have hyO : IsIntegral O y :=
    ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap k⟮x⟯, hq, minpoly.aeval]⟩
  have hz : g' * h ∈ Algebra.adjoin O {y} := by
    obtain ⟨p, hp⟩ : g' * h ∈ (aeval y : k⟮x⟯[X] →ₐ[k⟮x⟯] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
      trivial
    have hr : aeval y (p %ₘ G) = g' * h := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)]
      exact hp
    have hdegMod : ((p %ₘ G).natDegree : ℤ) < m.degree := by
      rw [← hGdeg]
      exact_mod_cast natDegree_modByMonic_lt p (minpoly.monic hyi) (minpoly.ne_one _ _)
    obtain ⟨r, hr'⟩ := (mem_lifts _).1 (hlift _ (val_coeff_le_one_of_natDegree_lt_degree b hc hy'
      hdegMod fun Q hQ => hr ▸ hreg Q hQ))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨r, by rw [← hr, ← hr', aeval_map_algebraMap]; rfl⟩
  have hmem : h ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin O {y})) := by
    rw [traceForm_dualSubmodule_adjoin O k⟮x⟯ htop hyO, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨g' * h, hz, by rw [smul_eq_mul, inv_mul_cancel_left₀ hg0]⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.1
    ((LinearMap.BilinForm.mem_dualSubmodule _).1 hmem 1 (Subalgebra.one_mem _))
  rw [Algebra.traceForm_apply, mul_one] at hr
  rw [← hr]
  exact r.2

end TraceIntegrality

-- Shared helper for P.M31357 and P.M63651
private theorem val_lt_one_le_exp_neg_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

-- Project 11 · P.M31357 · lines 10–121
section SimplePoleReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

private theorem val_sub_ev_mul_log_deriv_le_one (P : Place k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (dualDerivation k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.uniformizer_spec.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have hrord : P.ord r = 2 := by
    rw [Place.ord, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have hf0 : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := dualDerivation k P.u r with hsdef
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := valuation_uniformizer_deriv_le P hr0
    rw [hrord] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have hdf : dualDerivation k P.u f = 1 + s := by
    rw [hfu, map_add, deriv_self_of_separating (uniformizer_is_separating P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (dualDerivation k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [hdf]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := val_lt_one_le_exp_neg_one (P.valuation_sub_ev_lt_one hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact valuation_constant_le_one P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem val_algebraMap_mul_log_deriv_le_one (P : Place k F) (a : k) {f : F}
    (hf : P.1 f = 1) : P.1 (algebraMap k F a * (dualDerivation k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (valuation_constant_le_one P a) (uniformizer_deriv_preserves_integral P hf.le)

-- Project 11 · P.M31357 · w298534
/-- A linear combination of logarithmic derivatives `df_Q / f_Q` cancels the simple
poles of `h * du w` on the finite set `S`. Poles outside `S` are uncontrolled. -/
theorem exists_log_deriv_sum_sub_val_le_one {w : F} (hw : isSeparatingParameter k w)
    (S : Finset (Place k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * dualDerivation k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : Place k F → F) (a : Place k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (dualDerivation k w (f Q) / f Q)) *
        dualDerivation k P.u w) ≤ 1 := by
  classical
  have hex : ∀ Q : Place k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f hfQ hfP using hex
  have hunit : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have hsub := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [hsub, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have hsub := hfQ Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.uniformizer_spec.1] at hsub
    have := congrArg WithZero.log hsub
    simp at this
  refine ⟨f, fun Q => Q.ev (h * dualDerivation k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have hterm : ∀ Q, algebraMap k F (Q.ev (h * dualDerivation k Q.u w * Q.u)) *
      (dualDerivation k w (f Q) / f Q) * dualDerivation k P.u w =
      algebraMap k F (Q.ev (h * dualDerivation k Q.u w * Q.u)) *
        (dualDerivation k P.u (f Q) / f Q) := fun Q => by
    rw [normalized_deriv_chain_rule (uniformizer_is_separating P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => hterm Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (val_sub_ev_mul_log_deriv_le_one P (hh P hP) (hfQ P hP))
    (P.1.map_sum_le fun Q hQ => val_algebraMap_mul_log_deriv_le_one P _
      (hunit Q P hP (Finset.ne_of_mem_erase hQ).symm))

end SimplePoleReduction

-- Project 11 · P.M63651 · lines 10–86
section HigherPoleReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem val_uniformizer_zpow (P : Place k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem uniformizer_deriv_div_sub_zpow (P : Place k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0)
    (hM : 1 ≤ M) (a : k) :
    dualDerivation k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have hden : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    deriv_self_of_separating (uniformizer_is_separating P), smul_eq_mul, mul_one, zsmul_eq_mul,
    Algebra.smul_def, ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul,
    div_mul_cancel₀ _ hden]
  congr 2
  ring

private theorem val_sub_uniformizer_deriv_le_exp_pred (P : Place k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - dualDerivation k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, val_uniformizer_zpow]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - dualDerivation k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - dualDerivation k P.u (G - T) := by
    rw [map_sub, hT, uniformizer_deriv_div_sub_zpow P hk (by omega) a, sub_mul, mul_assoc,
      zpow_neg, ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, val_uniformizer_zpow, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (val_lt_one_le_exp_neg_one (P.valuation_sub_ev_lt_one hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have hGT0 : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have hGTord : P.ord (G - T) = 2 - (M : ℤ) := by
      rw [Place.ord, hG, WithZero.log_exp]
      ring
    refine (valuation_uniformizer_deriv_le P hGT0).trans (WithZero.exp_le_exp.2 ?_)
    rw [hGTord]
    omega

-- Project 11 · P.M63651 · w655412
/-- For `M ≥ 2` with `M - 1` nonzero in `k`, subtract an exact derivative `dw G` to
reduce the pole bound for `h * du w` on `S` from `M` to `M - 1`. Only `S` is controlled. -/
theorem exists_deriv_sub_val_le_exp_pred {w : F} (hw : isSeparatingParameter k w)
    (S : Finset (Place k F)) {M : ℕ} (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * dualDerivation k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S,
      Q.1 ((h - dualDerivation k w G) * dualDerivation k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * dualDerivation k Q.u w * Q.u ^ M) /
      ((1 - (M : ℤ) : ℤ) : k)) * Q.u ^ (1 - (M : ℤ)))
    fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (dualDerivation k w G),
    ← normalized_deriv_chain_rule (uniformizer_is_separating Q) hw G]
  exact val_sub_uniformizer_deriv_le_exp_pred Q hM hk (hh Q hQ) (hG Q hQ)

end HigherPoleReduction

-- Project 11 · P.M74426 · lines 10–196
section TraceDerivationCommutation

section MatrixDerivationHelpers

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem deriv_finset_prod {ι : Type*} [DecidableEq ι] (D : Derivation R A A)
    (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.prod_insert ha]
    simp only [↓reduceIte]
    have h1 : ∏ i ∈ s, (if i = a then D (f i) else f i) = ∏ i ∈ s, f i :=
      Finset.prod_congr rfl fun i hi => by
        simp [show i ≠ a by rintro rfl; exact ha hi]
    have h2 : ∀ j ∈ s, ∏ i ∈ insert a s, (if i = j then D (f i) else f i) =
        f a * ∏ i ∈ s, (if i = j then D (f i) else f i) := fun j hj => by
      rw [Finset.prod_insert ha]
      simp [show a ≠ j by rintro rfl; exact ha hj]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]
    ring

private theorem deriv_det {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation R A A)
    (M : Matrix n n A) : D M.det = (M.adjugate * M.map D).trace := by
  have hcol : ∀ σ : Equiv.Perm n, D (∏ i, M (σ i) i) =
      ∑ j, ∏ i, (M.updateCol j fun r => D (M r j)) (σ i) i := fun σ => by
    rw [deriv_finset_prod]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.updateCol_apply]
    split_ifs with h
    · subst h
      rfl
    · rfl
  calc D M.det = ∑ j, (M.updateCol j fun r => D (M r j)).det := by
        rw [Matrix.det_apply, map_sum]
        simp_rw [Matrix.det_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, map_zsmul, hcol, Finset.smul_sum]
        simp_rw [Units.smul_def]
    _ = (M.adjugate * M.map D).trace := by
        simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
        simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem deriv_eq_zero_of_separable_gen_zero {K B M : Type*} [Field K] [Field B]
    [Algebra K B] [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M] {t : B}
    [Algebra.IsSeparable K⟮t⟯ B] (E : Derivation K B M) (hE : E t = 0) : E = 0 := by
  have key : ∀ y ∈ K⟮t⟯, E y = 0 := fun y hy => by
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact hE
    | algebraMap a => exact E.map_algebraMap a
    | add y z _ _ a b => rw [map_add, a, b, add_zero]
    | inv y _ a => rw [E.leibniz_inv, a, smul_zero]
    | mul y z _ _ a b => rw [E.leibniz, a, b, smul_zero, smul_zero, add_zero]
  let _ : Module K⟮t⟯ M := Module.compHom M (algebraMap K⟮t⟯ B)
  have : IsScalarTower K⟮t⟯ B M := ⟨fun c a m => by
    show (c • a) • m = algebraMap K⟮t⟯ B c • a • m
    rw [Algebra.smul_def, mul_smul]⟩
  let E' : Derivation K⟮t⟯ B M := Derivation.mk'
    { toFun := E
      map_add' := map_add E
      map_smul' := fun c y => by
        rw [Algebra.smul_def, E.leibniz, show E (algebraMap K⟮t⟯ B c) = 0 from key _ c.2,
          smul_zero, add_zero]
        rfl }
    E.leibniz
  ext y
  have e := E'.map_aeval (minpoly K⟮t⟯ y) y
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at e
  rw [Derivation.zero_apply]
  exact e.resolve_left
    ((Algebra.IsSeparable.isSeparable K⟮t⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

private theorem matrix_map_deriv_trace {n : Type*} [Fintype n] (D : Derivation R A A)
    (M : Matrix n n A) : (M.map D).trace = D M.trace := by
  simp [Matrix.trace, map_sum]

end MatrixDerivationHelpers

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

private theorem hasParameter_adjoinSimple_of_mem {x : F} (w : k⟮x⟯)
    (hwF : isSeparatingParameter k (w : F)) : HasParameter k k⟮x⟯ := by
  refine HasParameter.sub k⟮x⟯ fun e => hwF.1 ?_
  have hmem : (w : F) ∈ (⊥ : IntermediateField k F) := e ▸ w.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [HasParameter k F] in
private theorem transcendental_of_separating_mem {x : F} (w : k⟮x⟯)
    (hwF : isSeparatingParameter k (w : F)) : Transcendental k x := by
  refine transcendental_iff_not_constant.2 fun ⟨a, e⟩ => hwF.1 ?_
  have hbot : k⟮x⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨a, e⟩)
  have hmem : (w : F) ∈ (⊥ : IntermediateField k F) := hbot ▸ w.2
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
  exact hc ▸ isAlgebraic_algebraMap c

private theorem finiteDimensional_adjoinSimple_of_separating_mem {x : F} (w : k⟮x⟯)
    (hwF : isSeparatingParameter k (w : F)) : FiniteDimensional k⟮x⟯ F :=
  finite_dimensional_over_parameter (transcendental_of_separating_mem w hwF)

private theorem dualDerivation_coe_eq {x : F} (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) (c : k⟮x⟯) :
    dualDerivation k (w : F) c = dualDerivation k w c := by
  have := hasParameter_adjoinSimple_of_mem w hwF
  have := hwK.2
  let E : Derivation k k⟮x⟯ F :=
    (dualDerivation k (w : F)).compAlgebraMap k⟮x⟯ -
      (Algebra.linearMap k⟮x⟯ F).compDer (dualDerivation k w)
  have hE : E w = 0 := by
    simp [E, deriv_self_of_separating hwF, deriv_self_of_separating hwK]
  have h := congrArg (fun E : Derivation k k⟮x⟯ F => E c)
    (deriv_eq_zero_of_separable_gen_zero E hE)
  simpa [E, sub_eq_zero] using h

private theorem basis_repr_dualDerivation {x : F} (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) {ι : Type} [Fintype ι] (b : Module.Basis ι k⟮x⟯ F)
    (v : F) (i : ι) :
    b.repr (dualDerivation k (w : F) v) i = dualDerivation k w (b.repr v i) +
      ∑ l, b.repr (dualDerivation k (w : F) (b l)) i * b.repr v l := by
  have hsmul : ∀ (c : k⟮x⟯) (f : F), dualDerivation k (w : F) (c • f) =
      c • dualDerivation k (w : F) f + dualDerivation k w c • f := fun c f => by
    simp only [Algebra.smul_def, Derivation.leibniz, IntermediateField.algebraMap_apply,
      dualDerivation_coe_eq w hwK hwF, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, hsmul, map_add, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · classical
    simp [Finsupp.single_apply]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem leftMulMatrix_dualDerivation {x : F} (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k⟮x⟯ F) (a : F) :
    Algebra.leftMulMatrix b (dualDerivation k (w : F) a) =
      (Algebra.leftMulMatrix b a).map (dualDerivation k w) +
        (Matrix.of fun i j => b.repr (dualDerivation k (w : F) (b j)) i) *
          Algebra.leftMulMatrix b a -
        Algebra.leftMulMatrix b a *
          Matrix.of fun i j => b.repr (dualDerivation k (w : F) (b j)) i := by
  ext i j
  have h : dualDerivation k (w : F) a * b j =
      dualDerivation k (w : F) (a * b j) - a * dualDerivation k (w : F) (b j) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [Algebra.leftMulMatrix_eq_repr_mul, h, map_sub, Finsupp.sub_apply,
    basis_repr_dualDerivation w hwK hwF b,
    ← Algebra.leftMulMatrix_mulVec_repr b a (dualDerivation k (w : F) (b j))]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul]

-- Project 11 · P.M74426 · w688954
/-- Commutation of `Algebra.trace k⟮x⟯ F` with `dualDerivation` along `w ∈ k⟮x⟯`. -/
theorem trace_deriv_eq_deriv_trace {x : F} (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) (g : F) :
    Algebra.trace k⟮x⟯ F (dualDerivation k (w : F) g) =
      dualDerivation k w (Algebra.trace k⟮x⟯ F g) := by
  have := finiteDimensional_adjoinSimple_of_separating_mem w hwF
  let b := Module.finBasis k⟮x⟯ F
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b,
    leftMulMatrix_dualDerivation w hwK hwF b, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm _ (Algebra.leftMulMatrix b g), add_sub_cancel_right,
    matrix_map_deriv_trace]

-- Project 11 · P.M74426 · w751815
/-- Logarithmic derivative of the norm equals the trace of the logarithmic derivative:
`Tr(df / f) = d(N f) / N f`. -/
theorem trace_log_deriv_eq_log_deriv_norm {x : F} (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) {f : F} (hf : f ≠ 0) :
    Algebra.trace k⟮x⟯ F (dualDerivation k (w : F) f / f) =
      dualDerivation k w (Algebra.norm k⟮x⟯ f) / Algebra.norm k⟮x⟯ f := by
  have := finiteDimensional_adjoinSimple_of_separating_mem w hwF
  let b := Module.finBasis k⟮x⟯ F
  set M := Algebra.leftMulMatrix b f with hM
  have hdet0 : M.det ≠ 0 := by
    rw [hM, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.2 hf
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet0
  have hinv : Algebra.leftMulMatrix b f⁻¹ = M⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [hM, ← map_mul, mul_inv_cancel₀ hf, map_one])).symm
  rw [div_eq_mul_inv, Algebra.trace_eq_matrix_trace b, map_mul, hinv,
    leftMulMatrix_dualDerivation w hwK hwF b, Algebra.norm_eq_matrix_det b, deriv_det, ← hM]
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_assoc _ M,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.trace_mul_comm (M * _),
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, add_sub_cancel_right,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm, smul_eq_mul, div_eq_inv_mul]

end TraceDerivationCommutation

end MordellPlaneCurvesReading
