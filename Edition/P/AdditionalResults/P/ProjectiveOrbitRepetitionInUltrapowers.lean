/- Reading edition
Develops repetition up to scaling for homogeneous orbits and transfers polynomial
evaluation, ideal vanishing and orbit conditions between ultrapower points and their
representatives.
-/

import P.AdditionalResults.P.ProjectiveRestrictionDataExistence
set_option autoImplicit false

namespace DerivationHeights.MinpolyAux
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground BoundContext.Generation2
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def SubmoduleModel (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem iterate_smul_of_homogeneous2 (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem SubmoduleModel.smul (h : SubmoduleModel K g y) {c : K} (hc : c ≠ 0) : SubmoduleModel K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [iterate_smul_of_homogeneous2 hg, iterate_smul_of_homogeneous2 hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem SubmoduleModel.map_mem2 (h : SubmoduleModel K g y) : SubmoduleModel K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem SubmoduleModel.lift (h : SubmoduleModel K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    SubmoduleModel K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, iterate_smul_of_homogeneous2 hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, iterate_smul_of_homogeneous2 hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem eval_smul2 {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → FinSuccPolynomial M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : map_mem2 F (c • y) = c ^ δ • map_mem2 F y := funext fun j => aeval_mul_of_is_homogeneous17 (hF j) c y

variable {σ : InfiniteDepthScaling} {ι ι' : Type}

theorem eventually_forall_of_choice {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def intStep (y : ι → σ.Q) (i : σ.I) : ι → Qbar := fun j => σ.rep (y j) i
def ultraMk2 (u : σ.I → ι → Qbar) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → Qbar) : σ.Q)
theorem eventually_rep_of_tuple [Finite ι] (u : σ.I → ι → Qbar) : ∀ᶠ i in σ.U, intStep (ultraMk2 u) i = u i :=
  (eventually_all.2 fun j => σ.rep_coe fun i => u i j).mono fun _ h => funext h
theorem eventually_intStep_smul [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, intStep (c • y) i = σ.rep c i • intStep y i :=
  (eventually_all.2 fun j => σ.represents_real_smul c (y j)).mono fun _ h => funext h
def componentwisePoly (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → Qbar) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def prob (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι Qbar := MvPolynomial.map (Pi.evalRingHom (fun _ => Qbar) i) (componentwisePoly P)
open Classical in
theorem coeff_polynomial_rep (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (prob P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [prob, coeff_map, componentwisePoly]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem eventually_rep_coeff (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (prob P i).coeff α :=
  (σ.eventually_rep_eq_zero_iff (P.coeff α)).mono fun i h => by
    rw [coeff_polynomial_rep]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem isHomogeneous_polynomial_rep {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (prob P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [coeff_polynomial_rep, if_pos e])
theorem eventually_rep_aeval2 (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (intStep y i) (prob P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (componentwisePoly P) = P := by
    rw [componentwisePoly, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.coe_rep _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (componentwisePoly P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.coe_rep _] at e'
  exact (σ.eventually_rep_eq_of_eq_coe e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => Qbar) i) _ _)
theorem exists_eventual_vanishing_relation [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → Qbar) → (ι' → Qbar) → Prop,
    ∀ v z, Γ ≤ defectIdeal σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (intStep v i) (intStep z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (prob g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.eq_iff_eventually_rep_eq (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [eventually_rep_aeval2 g (Sum.elim v z), σ.zero_represents_zero] with i a b
  rw [a, b, show intStep (Sum.elim v z) i = Sum.elim (intStep v i) (intStep z i) from funext fun j => by cases j <;> rfl]

theorem mapFilt (D : FrameReduction σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.eq_iff_eventually_rep_eq.2 (by
  filter_upwards [D.lim j α, σ.zero_represents_zero] with i a b
  rw [a, b]; exact by_contra fun h => e (D.fHomogeneous i j h)))
theorem eventually_rep_frame_map (D : FrameReduction σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, intStep (map_mem2 D.F y) i = map_mem2 (D.f i) (intStep y i) := by
  filter_upwards [eventually_all.2 fun j => eventually_rep_aeval2 (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (eventually_rep_coeff (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.fHomogeneous i j c)
  rw [c]; exact by_contra fun c => h (isHomogeneous_polynomial_rep (mapFilt D j) i c)

def slotDegree (t : σ.I → Qbar ≃ₐ[ℚ] Qbar) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → Qbar) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.eventually_rep_one.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.zero_represents_zero.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.represents_real_smul a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.represents_add a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem iff_forall_automorphism_fixed {a : σ.Q} : firstRadius a ↔ ∀ τ ∈ Set.range (slotDegree (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.coe_rep a)
  · refine (eventually_forall_of_choice (φ := fun i (t : Qbar ≃ₐ[ℚ] Qbar) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.coe_rep a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem smul_mem_of_defect (D : FrameReduction σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ defectIdeal σ.Q y)
    (h2 : ∀ᶠ i in σ.U, SubmoduleModel Qbar (map_mem2 (D.f i)) (intStep y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, firstRadius (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, le_defect_ideal_smul_of_homogeneous D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, eventually_intStep_smul c y, σ.eventually_rep_eq_zero_iff c] with i a b d
  show SubmoduleModel Qbar (map_mem2 (D.f i)) (intStep (c • y) i)
  rw [b]; exact a.smul (eval_smul2 (D.fHomogeneous i)) fun e => hc (d.1 e)

theorem norm2 : GaloisEquivThetaRatios := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := exists_limit_of_approx D.I D.prime
  have e := vanishingIdeal_up_eq.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := upperRay_eq_of_infinite_agreement (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, smul_mem_of_defect D.toFrameReduction hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          iff_forall_automorphism_fixed.2 fun τ hτ => by rw [map_mul, map_natCast, iff_forall_automorphism_fixed.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((upperRay_coeff G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := cast_val_of_dvd (Set.range (slotDegree (σ := σ))) (Y := D.P) hδ top_up (by rw [e]; exact D.hom) hl (mapFilt D.toFrameReduction)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => iff_forall_automorphism_fixed.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.diagonal_equalizer_stable p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => iff_forall_automorphism_fixed.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : FrameReduction σ := ⟨C.N, D.δ, D.two, fun i j => prob (C.G j) i, fun i j => isHomogeneous_polynomial_rep (C.homogG j) i, C.G, fun j α => eventually_rep_coeff _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, hZ2⟩ := exists_eventual_vanishing_relation C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ defectIdeal σ.Q (Sum.elim (ultraMk2 v) (ultraMk2 z)) := fun v z h => (hZ2 _ _).2 (by
    filter_upwards [h, eventually_rep_of_tuple v, eventually_rep_of_tuple z] with i a b c
    rwa [b, c])
  have hMapZ := eventually_forall_of_choice (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (map_mem2 (D.f i) u.1) (map_mem2 (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(hZ2 _ _).1 (C.step _ _ (hZ' _ _ h)), eventually_rep_frame_map D.toFrameReduction (ultraMk2 fun i => (u i).1), eventually_rep_frame_map E (ultraMk2 fun i => (u i).2),
        eventually_rep_of_tuple fun i => (u i).1, eventually_rep_of_tuple fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have hScaleZ := eventually_forall_of_choice (φ := fun i (u : _ × _ × Qbar) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.rep_coe fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.eventually_rep_eq_zero_iff c))).exists
      filter_upwards [(hZ2 _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        eventually_intStep_smul c (ultraMk2 fun i => (u i).1), eventually_intStep_smul (c ^ C.r) (ultraMk2 fun i => (u i).2.1), eventually_rep_of_tuple fun i => (u i).1,
        eventually_rep_of_tuple fun i => (u i).2.1, hc, σ.eventually_rep_pow c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have hNotInj := eventually_forall_of_choice (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ultraMk2 fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (ultraMk2 fun i => (u i).1))
      filter_upwards [eventually_rep_of_tuple fun i => (u i).2 a, eventually_rep_of_tuple fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (intStep · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.linearlyNormal_preserved⟩
  · have a0 : map_mem2 C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, smul_mem_of_defect E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      iff_forall_automorphism_fixed.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, eventually_rep_frame_map E y] with i a b
      exact b ▸ SubmoduleModel.map_mem2 (eval_smul2 (E.fHomogeneous i)) a
    · have := mem_defect_ideal_iff.1 (hy.2.1 (C.twist τ hτ j l))
      have s := map_aeval_of_commutes2 τ τ (fun _ => rfl) fun i => iff_forall_automorphism_fixed.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, hDense⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at hDense
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, hDense.2⟩, a2, fun j => iff_forall_automorphism_fixed.2 fun τ hτ => a3 τ hτ j, ?_⟩, hDense.1⟩
    filter_upwards [hp.2.2.2, (hZ2 _ _).1 a1, hMapZ, hScaleZ, hNotInj] with i b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size hNoInfinite
    exact SubmoduleModel.lift (eval_smul2 (D.fHomogeneous i)) b1 hδ (fun v z => first_index_card_le_two_pow_T (v, z)) (fun v z c hc h => first_construction_cost_le_size (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => hNoInfinite (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) b2

end
end DerivationHeights.MinpolyAux
