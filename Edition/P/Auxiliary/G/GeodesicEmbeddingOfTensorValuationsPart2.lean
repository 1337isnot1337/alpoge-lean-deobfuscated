/- Reading edition
Proves every tensor valuation, optionally asymptotically monotone, extends to a geodesic
valuation by adjoining interpolated points along segments, built through depth-indexed
interpolation trees and rounded discrete choices.
-/

module

public import P.Auxiliary.M.MixedValuationExtensionPart2
public import P.Auxiliary.V.ValuationRestrictionAndConvexityPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

def satisfiesOpt (O : Option GrowthClass) (F : TensorValuation P) : Prop := ∀ O' ∈ O, F.AsympMonotone O'

private theorem satisfiesOpt.comap_preserves_optional_bound {Q : Type} {O : Option GrowthClass} {F : TensorValuation P} (hF : F.satisfiesOpt O)
    (f : Q → P) : (F.comap2 f).satisfiesOpt O :=
  fun O' h => AsympMonotone.comap2 (hF O' h) f

private theorem exists_mixture_extension2 {Z Ω : Type} [Fintype Ω] {O : Option GrowthClass} (hF : F.satisfiesOpt O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, hRestrict15, hle⟩ : ∃ G : TensorValuation (P ⊕ Z), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.exists_mixture_extension w hw hw1 σ).imp fun _ h => ⟨by simp [satisfiesOpt], h⟩
    | some O => exact (F.exists_asympMonotone_extension O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, hRestrict15, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.comap_d _ a b))

private noncomputable def roundedChoice (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem exists_rounded_average {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def leftEndpoint : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def offset : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem d_base_choice_le (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (leftEndpoint a) (Sum.elim id (roundedChoice N ω) a) ≤ F.offset a := by
  rcases a with p | z <;> simp [leftEndpoint, offset, roundedChoice, F.d_self]
  split_ifs <;> simp [F.d_self, F.d_nonneg]

private theorem exists_approx_interpolation {O : Option GrowthClass} (hF : F.satisfiesOpt O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.offset a + F.d (leftEndpoint a) (leftEndpoint b) + F.offset b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, hRestrict15, hGSpec⟩ :=
    F.exists_mixture_extension2 hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (roundedChoice N)
  refine ⟨G, hG, hRestrict15, fun a b => (hGSpec a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.d_base_choice_le N ω a
    rw [F.d_comm] at h1
    linarith [F.d_base_choice_le N ω b,
      F.d_triangle (Sum.elim id (roundedChoice N ω) a) (leftEndpoint a) (Sum.elim id (roundedChoice N ω) b),
      F.d_triangle (leftEndpoint a) (leftEndpoint b) (Sum.elim id (roundedChoice N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := exists_rounded_average hN hr
  have hd := F.d_nonneg p q
  refine ⟨(hGSpec _ _).trans ?_, (hGSpec _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, roundedChoice, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.d_self, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem exists_interpolation_extension (O : Option GrowthClass) (hF : F.satisfiesOpt O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG hRestrict15 hAgree6 hDistPair using
    fun n : ℕ => F.exists_approx_interpolation hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, hLimit7⟩ :=
    exists_ultralimit (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hAgree6 n a b⟩
  have hComapInlEqF : L.comap2 Sum.inl = F := TensorValuation.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← hRestrict15 n]; rfl)
  refine ⟨L, fun O' h => hLimit7 O' (.of_forall fun n => hG n O' h), hComapInlEqF, fun p q r hr => ?_⟩
  have hDistInlEq : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.comap_d Sum.inl p q, hComapInlEqF]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendsto_d hL _ _) t fun n => by
    simpa using (hDistPair n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_d hL _ _) tendsto_const_nhds
    fun n => (hDistPair n p q r hr).2
  have h3 := L.d_triangle (.inl p) (.inr (p, q, r)) (.inl q)
  rw [hDistInlEq] at h3
  constructor <;> linarith

private inductive InterpTree (P : Type) : Type
  | of (p : P)
  | interp (a b : InterpTree P) (r : ℝ)

private def InterpTree.depth : InterpTree P → ℕ
  | .of _ => 0
  | .interp a b _ => max a.depth b.depth + 1

private def InterpTree.leftLeaf : InterpTree P → P
  | .of p => p
  | .interp a _ _ => a.leftLeaf

private def InterpTree.splitAtDepth (n : ℕ) : InterpTree P → InterpTree P ⊕ InterpTree P × InterpTree P × ℝ
  | .of p => .inl (.of p)
  | .interp a b r => if max a.depth b.depth + 1 ≤ n then .inl (.interp a b r) else .inr (a, b, r)

private theorem InterpTree.truncate_of_depth_le {n : ℕ} {t : InterpTree P} (h : t.depth ≤ n) :
    t.splitAtDepth n = .inl t := by
  cases t with
  | of p => rfl
  | interp a b r => simp only [InterpTree.splitAtDepth]; exact if_pos h

private def AgreeThroughDepth (n : ℕ) (H K : TensorValuation (InterpTree P)) : Prop :=
  ∀ x : LabeledTensor (InterpTree P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem AgreeThroughDepth.d_eq2 {n : ℕ} {H K : TensorValuation (InterpTree P)} (h : AgreeThroughDepth n H K) {a b : InterpTree P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem exists_extension_interpolating_next_depth {O : Option GrowthClass} (n : ℕ)
    (H : {H : TensorValuation (InterpTree P) // H.satisfiesOpt O}) :
    ∃ K : {H : TensorValuation (InterpTree P) // H.satisfiesOpt O}, AgreeThroughDepth n K.1 H.1 ∧
      ∀ a b : InterpTree P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.interp a b r) = r * H.1.d a b ∧ K.1.d (.interp a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, hGExtension⟩ := H.1.exists_interpolation_extension O H.2
  refine ⟨⟨G.comap2 (InterpTree.splitAtDepth n), hG.comap_preserves_optional_bound _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : InterpTree.splitAtDepth n ∘ x.y = Sum.inl ∘ x.y := funext fun v => InterpTree.truncate_of_depth_le (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : InterpTree.splitAtDepth n (.interp a b r) = .inr (a, b, r) := by
    simp only [InterpTree.splitAtDepth]; exact if_neg (by omega)
  simp only [comap_d, InterpTree.truncate_of_depth_le (show a.depth ≤ n by omega),
    InterpTree.truncate_of_depth_le (show b.depth ≤ n by omega), hg]
  exact hGExtension a b r hr

theorem exists_geodesic_embedding (O : Option GrowthClass) (hF : F.satisfiesOpt O) :
    ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F ∧ G.toTensorValuation.satisfiesOpt O := by
  choose R hRA hRAux using
    fun n (H : {H : TensorValuation (InterpTree P) // H.satisfiesOpt O}) => exists_extension_interpolating_next_depth n H
  let S : ℕ → {H : TensorValuation (InterpTree P) // H.satisfiesOpt O} := fun n =>
    Nat.rec ⟨F.comap2 InterpTree.leftLeaf, hF.comap_preserves_optional_bound _⟩ R n
  have hSequenceCompatible : ∀ n m, n ≤ m → AgreeThroughDepth n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : LabeledTensor (InterpTree P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : LabeledTensor (InterpTree P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (hSequenceCompatible _ m hm x (hD x)).symm
  obtain ⟨L, hLimit, hLimit7⟩ := exists_limit_of_tendsto (fun m => (S m).1) _ lim
  have agree : ∀ k, AgreeThroughDepth k L (S k).1 := fun k x hx => by
    rw [hLimit]
    exact (hSequenceCompatible _ _ (le_max_left _ k) x (hD x)).symm.trans (hSequenceCompatible k _ (le_max_right _ k) x hx)
  refine ⟨InterpTree P, ⟨L, InterpTree.interp, fun p q r hr => ?_⟩, InterpTree.of, ?_,
    fun O' h => hLimit7 O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).d_eq2 (h.trans (Nat.le_succ _)) (le_refl (InterpTree.interp p q r).depth),
      (agree _).d_eq2 (le_refl (InterpTree.interp p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).d_eq2 h h']
    exact hRAux _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem hull2 : ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.exists_geodesic_embedding none (by simp [satisfiesOpt])
  exact ⟨Q, G, i, h⟩

theorem exists_geodesic_embedding_of {O : GrowthClass} (hF : F.AsympMonotone O) :
    ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F ∧ G.AsympMonotone O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.exists_geodesic_embedding (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end TensorValuation

end AuxiliaryTheory
